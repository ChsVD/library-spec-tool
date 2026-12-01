"""Task-local source delivery and versioned call context."""
import copy
import json

from . import fm_roles
from .exchange import BODY_REVIEWER, BODY_TOOLS, ExchangeLimit, TOOLS
from .materials import MaterialReadError
from .schedule import digest


def delivery_size(value):
    return len(json.dumps(value, ensure_ascii=False))


class CompilationContext:
    def __init__(self, materials, nodes, members):
        self.arguments = {}
        for ident in members:
            for unit in nodes[ident].get("translation_units", []):
                alias = materials.alias(unit["library"], unit["path"])
                if alias in materials.compile_args:
                    self.arguments[alias] = materials.compile_args[alias]

    def query(self, action, budget):
        requested = action.get("units", [])
        if (not isinstance(requested, list) or any(not isinstance(key, str) or key not in self.arguments
                                                  for key in requested)
                or len(set(requested)) != len(requested)):
            raise ValueError("units must name distinct translation units of this task")
        units = requested or sorted(self.arguments)
        scope = digest(units)[:16]
        cursor = action.get("cursor")
        index, start = 0, 0
        if cursor is not None:
            if (not isinstance(cursor, list) or len(cursor) != 3 or cursor[0] != scope
                    or type(cursor[1]) is not int or not 0 <= cursor[1] < len(units)
                    or type(cursor[2]) is not int or cursor[2] < 0):
                raise ValueError("invalid compilation context cursor")
            index, start = cursor[1:]

        def next_action(position, offset=0):
            if position >= len(units):
                return None
            return {"tool": "get_compilation_context", "units": requested, "cursor": [scope, position, offset]}

        result = {"compile_arguments": {}, "unit_count": len(units), "next_action": None}
        for position in range(index, len(units)):
            key = units[position]
            result["next_action"] = next_action(position + 1)
            if not start:
                result["compile_arguments"][key] = self.arguments[key]
                if delivery_size(result) <= budget:
                    continue
                del result["compile_arguments"][key]
                if result["compile_arguments"]:
                    result["next_action"] = next_action(position)
                    return result
            encoded = json.dumps(self.arguments[key], ensure_ascii=False)
            if start >= len(encoded):
                raise ValueError("compilation command cursor is outside the encoded arguments")
            low, high = start, min(len(encoded), start + budget)
            while low < high:
                end = (low + high + 1) // 2
                fragment = {"unit": key, "start_char": start, "end_char": end,
                            "total_chars": len(encoded), "text": encoded[start:end]}
                following = next_action(position + 1) if end == len(encoded) else next_action(position, end)
                if delivery_size({**result, "fragment": fragment, "next_action": following}) <= budget:
                    low = end
                else:
                    high = end - 1
            if low > start:
                result["fragment"] = {"unit": key, "start_char": start, "end_char": low,
                                      "total_chars": len(encoded), "text": encoded[start:low]}
            else:
                result["not_delivered"] = True
            result["next_action"] = next_action(position + 1) if low == len(encoded) else next_action(position, low)
            return result
        return result


def source_reference(path, start, end, sha256):
    return {"path": path, "start": start, "end": end, "sha256": sha256}


def continuation(ref, start):
    return {"tool": "read", "path": ref["path"], "start": start, "end": ref["end"],
            "count": min(200, ref["end"] - start + 1)}


def split_covered(start, end, intervals):
    """Yield uncovered gaps and covered intervals in source order."""
    first = start
    for before, after in sorted(intervals):
        if first > end:
            break
        if after < first or before > end:
            continue
        if first < before:
            yield first, before - 1, False
        stop = min(end, after)
        yield max(first, before), stop, True
        first = stop + 1
    if first <= end:
        yield first, end, False


class SourceDelivery:
    def __init__(self, reader, packet, cap):
        self.reader = reader
        self.packet = packet
        self.cap = cap
        self.files = {}
        self.delivered = {}

    def lines(self, path):
        if path not in self.files:
            try:
                self.files[path] = self.reader.lines(path)
            except (ValueError, OSError) as exc:
                raise MaterialReadError(f"cannot read required source {path}: {exc}") from exc
        return self.files[path]

    def reserve(self, group, key, path, start, end):
        lines, sha = self.lines(path)
        if not 1 <= start <= end <= len(lines):
            raise MaterialReadError(f"invalid source interval: {path}:{start}-{end}")
        ref = source_reference(path, start, end, sha)
        group[key] = {**ref, "truncated": True, "next_action": continuation(ref, start)}
        return group, key, ref, lines

    def deliver(self, group, key, ref, lines):
        path, start, end, sha = (ref[k] for k in ("path", "start", "end", "sha256"))
        intervals = self.delivered.setdefault(path, [])
        ranges = list(split_covered(start, end, intervals))
        if len(ranges) == 1 and ranges[0][2]:
            group[key] = {**ref, "from_packet": True}
            return True
        segments = []
        for first, last, covered in ranges:
            if covered:
                segments.append({**source_reference(path, first, last, sha), "from_packet": True})
                continue
            original = group[key]

            def with_text(stop):
                delivered = source_reference(path, first, stop, sha)
                delivered["text"] = "\n".join(lines[first - 1:stop])
                self.reader.attach_definitions(delivered)
                parts = [*segments, delivered]
                if stop == end and len(parts) == 1:
                    return delivered
                record = {**ref, "segments": parts}
                if stop < end:
                    record.update(truncated=True, next_action=continuation(ref, stop + 1))
                return record

            low, high = first - 1, last
            while low < high:
                middle = (low + high + 1) // 2
                group[key] = with_text(middle)
                if delivery_size(self.packet) <= self.cap:
                    low = middle
                else:
                    high = middle - 1
            if low < first:
                group[key] = original
                return False
            group[key] = with_text(low)
            self.reader.record_read(path, first, low, sha)
            intervals.append((first, low))
            if low < last:
                return False
            item = group[key]
            segments = item.get("segments", [item])
        if len(segments) > 1:
            group[key] = {**ref, "segments": segments}
        return True


def contract_view(row):
    return {key: val for key, val in row.items() if key != "prior_calls"}


def distinct_terms(row, registry, *, provider=False):
    row = dict(row)
    groups = ({"provider_contract": ("cases", "semantics", "body_review", "interface_version",
                                      "interface_clauses")}
              if provider else {
                  "caller_contract": ("caller_cases", "caller_assumptions", "caller_symbols", "caller_body_review"),
                  "callee_contract": ("callee_cases", "callee_semantics", "callee_body_review",
                                      "interface_version", "interface_clauses"),
              })
    for prefix, keys in groups.items():
        fields = {key: row.pop(key) for key in keys if key in row}
        if fields:
            version = digest(fields)
            if version in registry:
                row[f"{prefix}_ref"] = version
            else:
                registry.add(version)
                row.update(fields)
                row[f"{prefix}_version"] = version
    return row


class ContractContext:
    """Freeze scoped data before the agent receives its first request."""
    def __init__(self, call_rows, reader):
        self.rows = copy.deepcopy({key: with_availability(row) for key, row in call_rows.items()})
        self.reader = reader

    def delivered(self, section, key, row):
        snapshot = with_availability(row) if section == "calls" else row
        return (section, key, digest(snapshot)) in self.reader.contract_evidence

    def query(self, action):
        return self.get_contract_context(action.get("call_ids"), action.get("purpose"),
                                         cursor=action.get("cursor", 0), start_char=action.get("start_char", 0))

    def get_contract_context(self, ids, purpose, *, cursor=0, start_char=0):
        if (not isinstance(ids, list) or not ids or len(ids) > 100
                or any(not isinstance(key, str) or key not in self.rows for key in ids)
                or len(set(ids)) != len(ids)):
            raise ValueError("call_ids must be distinct IDs in this task's contract context (1–100)")
        if not isinstance(purpose, str) or not purpose.strip() or len(purpose) > 200:
            raise ValueError("purpose must identify the evidence sought (1–200 characters)")
        entries = [("calls", key, self.rows[key]) for key in ids]
        providers = {}
        for key in ids:
            providers.update(self.rows[key].get("prior_calls", {}))
        entries.extend(("prior_call_material", key, providers[key]) for key in providers)
        cursor = self.reader.integer({"cursor": cursor}, "cursor", 0, 0, len(entries) - 1)
        start_char = self.reader.integer({"start_char": start_char}, "start_char", 0, 0, 8_000_000)
        cap = min(24000, self.reader.delivery_budget)
        result = {"calls": {}, "prior_call_material": {}, "source": {}, "truncated": True, "next_action": None}
        action = {"tool": "get_contract_context", "call_ids": ids, "purpose": purpose}
        registry = set()
        delivered_rows = []
        for offset, (section, key, row) in enumerate(entries[cursor:], cursor):
            item = contract_view(row)
            if section == "calls":
                item["prior_calls"] = list(row.get("prior_calls", {}))
            item = distinct_terms(item, registry, provider=section != "calls")
            result[section][key] = item
            result["next_action"] = {**action, "cursor": offset + 1} if offset + 1 < len(entries) else None
            if start_char or delivery_size(result) > cap:
                del result[section][key]
                if offset == cursor:
                    return self.deliver_fragment(result, cap, action, entries, cursor, start_char, item)
                result["next_action"] = {**action, "cursor": offset}
                break
            self.reader.contract_evidence.add((section, key, digest(row)))
            delivered_rows.append(row)
        else:
            result["truncated"] = False
        self.deliver_sources(result, cap, delivered_rows)
        return result

    def deliver_fragment(self, result, cap, action, entries, cursor, start, item):
        section, key, row = entries[cursor]
        version = digest(row)
        encoded = json.dumps(item, ensure_ascii=False)
        if start >= len(encoded):
            raise ValueError("start_char exceeds the size of the selected context record")

        def partial(end):
            if end < len(encoded):
                next_action = {**action, "cursor": cursor, "start_char": end}
            elif cursor + 1 < len(entries):
                next_action = {**action, "cursor": cursor + 1}
            else:
                next_action = None
            fragment = {"section": section, "id": key, "version": version, "start_char": start,
                        "end_char": end, "total_chars": len(encoded), "text": encoded[start:end]}
            return {**result, "fragment": fragment, "truncated": next_action is not None, "next_action": next_action}

        low, high = start, min(len(encoded), start + cap)
        while low < high:
            middle = (low + high + 1) // 2
            if delivery_size(partial(middle)) <= cap:
                low = middle
            else:
                high = middle - 1
        if low == start:
            raise ValueError("no contract text fits the remaining delivery budget")
        result = partial(low)
        identity = (section, key, version)
        if self.reader.record_part(self.reader.contract_parts, identity, start, low, len(encoded)):
            self.reader.contract_evidence.add(identity)
            self.deliver_sources(result, cap, [row])
        return result

    def deliver_sources(self, result, cap, rows):
        materials = self.reader.materials
        delivery = SourceDelivery(self.reader, result, cap)
        delivery.delivered = {path: [(start, end) for start, end, sha in intervals
                                     if sha == materials.digests.get(path)]
                              for path, intervals in self.reader.reads.items()}
        ranges = set()
        for row in rows:
            if location := call_location(row["call"], materials):
                path, line = location
                ranges.add((path, line, line))
            ref = row.get("interface_version") or {}
            if ref.get("path") in materials.paths:
                ranges.add((ref["path"], ref["start"], ref["end"]))
        for path, start, end in sorted(ranges):
            key = str(len(result["source"]))
            group = result["source"]
            request = delivery.reserve(group, key, path, start, end)
            if delivery_size(result) > cap:
                del group[key]
                result["truncated"] = True
                break
            if not delivery.deliver(*request):
                result["truncated"] = True


def call_location(call, materials):
    row = call["location"]
    path, line = row.get("path"), row.get("line")
    if path in materials.paths and type(line) is int and line > 0:
        return path, line
    return None


def basic_context(task):
    contracts = {**task.get("upstream", {}), **task.get("peer_contracts", {})}
    rows = {}
    for key, call in {**task.get("outgoing", {}), **task.get("incoming", {})}.items():
        caller = contracts.get(call["caller"]) or {}
        callee = contracts.get(call["callee"]) or {}
        rows[key] = {"call": call, "caller_cases": caller.get("cases", []),
                     "requirement": next((req for req in caller.get("call_requirements", [])
                                          if req["call_id"] == key), None),
                     "callee_cases": callee.get("cases", []),
                     "callee_body_review": callee.get("body_review"),
                     "callee_status": "available" if callee.get("cases") else "not_available",
                     "prior_calls": {}}
    return rows


def with_availability(row):
    if row.get("callee_cases"):
        status = "available"
    elif row.get("interface_clauses"):
        status = "interface_contract"
    else:
        status = "not_available"
    return {**row, "callee_status": status}


def build_packet(task, budget, *, materials, reader, nodes, audit=None, extra=None, prompt=None, guide="", role=None):
    """Return the scoped first delivery and register only the material it contains."""
    role = role or task.get("role")
    if role == "edge":
        fields = {"members", "functions", "outgoing", "kind", "role", "function_id", "basis", "task_id",
                  "material_versions"}
        task = {key: val for key, val in task.items() if key in fields}
        audit = None
    if "functions" in task:
        task = {**task, "functions": {ident: {key: value for key, value in node.items()
                                              if key != "translation_units"}
                                      for ident, node in task["functions"].items()}}
    if prompt in (fm_roles.WRITER, fm_roles.BODY, fm_roles.CALL, fm_roles.COMBINED):
        task = {k: v for k, v in task.items() if k not in
                ("component_members", "basis", "material_versions", "context_chars")}
        if prompt == fm_roles.WRITER:
            incoming = task.get("incoming", {})
            task["upstream"] = {ident: {**{k: v for k, v in parent.items() if k in ("cases", "assumptions")},
                                        "call_requirements": [req for req in parent.get("call_requirements", [])
                                                              if req["call_id"] in incoming]}
                                for ident, parent in task.get("upstream", {}).items() if parent}
    local_body = prompt in (BODY_REVIEWER, fm_roles.BODY)
    if local_body:
        # Retain parent demands, without inviting an independent audit of every parent.
        task = {**task, "incoming": {}, "upstream": {ident: {"call_requirements": row["call_requirements"]}
                                                     for ident, row in task.get("upstream", {}).items()
                                                     if row and row.get("call_requirements")}}
        reader.scoped_body_read = True
        reader.body_ranges = {}
        audit = {}
    extra = dict(extra or {})
    binding_refs = extra.pop("binding_refs", [])
    cap = budget
    if prompt is not None:
        cap -= len(prompt + "\n" + (BODY_TOOLS if local_body else TOOLS) + "\n" + guide) + 6000
        # Keep enough exchange space to follow a continuation from the first packet.
        cap -= min(24000, max(0, cap // 4))
    task_calls = {**task.get("outgoing", {}), **task.get("incoming", {})}
    packet = {"task": task, "source": {}, "caller_context": [], "reuse_contracts": {},
              "configuration": getattr(materials, "configuration", None),
              "compile_arguments": {}, **(extra or {}),
              "packet": {"truncated": True}}
    if role != "edge" and not local_body:
        packet.update(reference_paths=materials.reference_paths, background_paths=materials.background)
    if role:
        packet["packet"]["role"] = role
    source = SourceDelivery(reader, packet, cap)
    compilation = CompilationContext(materials, nodes, task["members"])
    if compilation.arguments:
        reader.contract_actions = {**getattr(reader, "contract_actions", {}),
                                   "get_compilation_context": lambda action: compilation.query(
                                       action, min(10000, reader.delivery_budget))}
        first = compilation.query({}, min(4200, cap // 8))
        packet["compile_arguments"] = first.pop("compile_arguments")
        if first["next_action"]:
            packet["compilation_context"] = first
    required, essential, optional = [], [], []
    if role != "edge" and materials.top_level_spec:
        packet["top_level_requirements"] = {}
        for path in materials.top_level_spec:
            lines, sha = source.lines(path)
            group = packet["top_level_requirements"]
            if lines:
                required.append(source.reserve(group, path, path, 1, len(lines)))
            else:
                group[path] = {"path": path, "sha256": sha, "text": ""}
        reader.required_specs = [{key: ref[key] for key in ("path", "start", "end")}
                                 for _, _, ref, _ in required]
    for ident in task["members"]:
        node = nodes[ident]
        loc = node["source"]
        path = materials.alias(node["library"], loc["path"])
        essential.append(source.reserve(packet["source"], ident, path, loc["line"], loc["end_line"]))
    reuse = {call["callee"] for call in task_calls.values() if call["kind"] == "reuse" and role != "edge"}
    for ident in sorted(reuse & materials.contracts.keys()):
        optional.append(source.reserve(packet["reuse_contracts"], ident, **materials.contracts[ident]))
    for path, line in sorted({loc for call in task.get("incoming", {}).values()
                              if (loc := call_location(call, materials))}):
        lines, _ = source.lines(path)
        key = len(packet["caller_context"])
        packet["caller_context"].append(None)
        optional.append(source.reserve(packet["caller_context"], key, path,
                                       max(1, line - 2), min(len(lines), line + 2)))
    context_rows = {}
    if role != "edge":
        context_rows = basic_context(task) if audit is None else audit
    context = ContractContext(context_rows, reader)
    if context_rows:
        reader.contract_actions = {**getattr(reader, "contract_actions", {}),
                                   "get_contract_context": context.query}
        reader.scoped_contract_context = context
    if local_body:
        for _, _, ref, _ in required + essential + optional:
            reader.body_ranges.setdefault(ref["path"], []).append((ref["start"], ref["end"]))
        for ref in binding_refs:
            reader.body_ranges.setdefault(ref["path"], []).append((ref["start"], ref["end"]))
    cited = {}
    for field in ("drafts", "previous_drafts"):
        for draft in packet.get(field, {}).values():
            for record in [draft, *draft.get("common_needs", [])]:
                for ref in record.get("evidence", []):
                    if not local_body or reader.body_contains(ref):
                        cited[ref["path"], ref["start"], ref["end"]] = ref
    if cited:
        packet["cited_sources"] = [None] * len(cited)
        for index, ref in enumerate(cited.values()):
            optional.append(source.reserve(packet["cited_sources"], index, **ref))
    if audit is not None:
        packet["audit_calls"] = {key: {"call": row["call"], "context_pending": True}
                                 for key, row in audit.items()}
        packet["prior_call_material"] = {}
        packet["comparison_source"] = []
        sites = set()
        for row in audit.values():
            calls = [row["call"], *(p["call"] for p in row.get("prior_calls", {}).values())]
            sites.update(loc for call in calls if (loc := call_location(call, materials)))
        for path, line in sorted(sites):
            key = len(packet["comparison_source"])
            packet["comparison_source"].append(None)
            optional.append(source.reserve(packet["comparison_source"], key, path, line, line))
        if role == "review":
            packet["callee_context"] = {}
            callees = {row["call"]["callee"] for row in audit.values() if row["call"]["kind"] == "internal"}
            for ident in sorted((callees & nodes.keys()) - set(task["members"])):
                node = nodes[ident]
                loc = node["source"]
                path = materials.alias(node["library"], loc["path"])
                optional.append(source.reserve(packet["callee_context"], ident, path, loc["line"], loc["end_line"]))
    if delivery_size(packet) > cap:
        raise ExchangeLimit("task metadata and continuation references exceed the packet budget")
    complete = True
    if required:
        available = cap - delivery_size(packet)
        source.cap = cap - available * 2 // 3 if essential or context_rows else cap
        for request in required:
            complete = source.deliver(*request) and complete
        source.cap = cap
    if essential:
        source.cap = (delivery_size(packet) + cap) // 2 if context_rows else cap
        for request in essential:
            complete = source.deliver(*request) and complete
        source.cap = cap
    body_review = role == "review" and task.get("kind") == "review_body"
    if body_review and binding_refs:
        group = []
        packet["binding_sources"] = group
        for path, start, end in dict.fromkeys((r["path"], r["start"], r["end"]) for r in binding_refs):
            group.append(None)
            request = source.reserve(group, len(group)-1, path, start, end)
            if delivery_size(packet) > cap - 80:
                group.pop()
                packet["binding_sources_omitted"] = True
                complete = False
                break
            complete = source.deliver(*request) and complete
    if body_review or (role == "write" and task.get("kind") in ("generate", "revise_body")):
        from .call_syntax import writing_fragments
        available = min(9000, cap - delivery_size(packet) - 180)
        if available > 0:
            fragments = []
            section = "configured_source" if body_review else "writing_source"
            packet[section] = {"fragments": fragments, "omitted": False}
            for ident in task["members"]:
                node = nodes[ident]
                alias = materials.alias(node["library"], node["source"]["path"])
                for row in writing_fragments(materials, node, alias, reader):
                    if local_body and "candidate" in row:
                        reader.body_ranges.setdefault(row["path"], []).append((row["start"], row["end"]))
                    size = delivery_size(row) + 2
                    if size > available:
                        packet[section]["omitted"] = True
                        continue
                    fragments.append(row)
                    available -= size
                    if "candidate" in row:
                        reader.excerpt(row["path"], row["start"], row["end"])
    if audit is not None:
        registry = set()
        providers = {}
        for key, row in context.rows.items():
            providers.update(row.get("prior_calls", {}))
            item = {**contract_view(row), "prior_calls": list(row.get("prior_calls", {}))}
            if not add_context(packet, cap, registry, "audit_calls", key, item):
                complete = False
            else:
                reader.contract_evidence.add(("calls", key, digest(row)))
        for key, row in providers.items():
            if not add_context(packet, cap, registry, "prior_call_material", key, row):
                complete = False
            else:
                reader.contract_evidence.add(("prior_call_material", key, digest(row)))
    for request in optional:
        complete = source.deliver(*request) and complete
    if complete and delivery_size(packet) < cap:
        packet["packet"]["truncated"] = False
    return packet


def add_context(packet, cap, registry, section, key, row):
    previous = packet[section].get(key)
    before = set(registry)
    packet[section][key] = distinct_terms(row, registry, provider=section == "prior_call_material")
    if delivery_size(packet) <= cap:
        return True
    if previous is not None:
        packet[section][key] = previous
    else:
        del packet[section][key]
    registry.clear()
    registry.update(before)
    return False
