"""Resolve indexed Clang call sites through source-backed callback values."""
from collections import defaultdict
import hashlib
import json
from pathlib import Path

from stage1.graph import function_id
from stage1.inputs import sha256
from stage1.value_flow import function_refs
from .materials import relocated_source_alias


def unique(records):
    return list({json.dumps(row, sort_keys=True, ensure_ascii=False): row for row in records}.values())


def index_source(provenance):
    key = "value_flow_index" if "value_flow_index" in provenance else "raw_graph"
    return provenance.get(key), provenance.get(key + "_sha256")


class TraceIndex:
    def __init__(self, materials, stage1):
        self.materials = materials
        self.nodes = stage1["graph"]["nodes"]
        self.config = stage1.get("configuration")
        self.failed = [
            {"path": materials.alias(row["library"], row["path"]), "status": row["status"]}
            for row in stage1.get("coverage", {}).get("translation_units", [])
            if row["status"] != "parsed"
        ]
        self.index_gap = None
        self.units = {}
        self.aliases = {str(path): alias for alias, path in materials.paths.items()}
        self.project = None
        self.roots = sorted(materials.sources.items(), key=lambda item: -len(item[1]))
        self.declared = {}
        self.external = defaultdict(set)
        self.by_caller = defaultdict(list)
        self.slots = {}
        self.writes = defaultdict(list)
        self.field_writes = defaultdict(list)
        self.incoming = defaultdict(list)
        self.addressed = set()
        self.build(self.read_index(stage1.get("provenance", {})))

    def read_index(self, provenance):
        name, expected = index_source(provenance)
        if not isinstance(name, str) or Path(name).name != name:
            self.index_gap = "missing_translation_unit_index"
            return {}
        try:
            root = self.materials.root.resolve()
            path = (root / name).resolve(strict=True)
            if not path.is_relative_to(root):
                raise ValueError("translation unit index outside snapshot")
            if expected and expected != sha256(path):
                raise ValueError("translation unit index digest differs from stage-one provenance")
            if "value_flow_index" in provenance:
                with path.open(encoding="utf-8") as stream:
                    header = json.loads(stream.readline())
                    if not isinstance(header, dict) or header.get("schema_version") != 1:
                        raise ValueError("unsupported translation unit index")
                    project = header.get("project")
                    if not isinstance(project, str) or not Path(project).is_absolute():
                        raise ValueError("translation unit index lacks a snapshot root")
                    self.project = project.rstrip("/") + "/"
                    return {"units": [json.loads(line) for line in stream]}
            with path.open("rb") as stream:
                # Old graph archives can be gigabytes and have no value-flow records.
                # Scan for the field in bounded chunks before attempting JSON decoding.
                marker = b'"value_flow"'
                tail = b""
                while block := stream.read(1 << 20):
                    block = tail + block
                    if marker in block:
                        break
                    tail = block[-len(marker) + 1:]
                else:
                    self.index_gap = "missing_value_flow_index"
                    return {}
                stream.seek(0)
                raw = json.load(stream)
            if not isinstance(raw, dict) or not isinstance(raw.get("units"), list):
                raise ValueError("invalid raw graph")
            return raw
        except (OSError, ValueError):
            self.index_gap = "unavailable_translation_unit_index"
            return {}

    def alias(self, path):
        if path in self.aliases:
            return self.aliases[path]
        if self.project:
            return "project/" + path[len(self.project):] if path.startswith(self.project) else None
        return relocated_source_alias(path, self.materials.paths)

    def location(self, row):
        if (not isinstance(row, dict) or not isinstance(row.get("path"), str)
                or type(row.get("line")) is not int or type(row.get("column")) is not int):
            return None
        alias = self.alias(row["path"])
        if alias and alias in self.materials.paths:
            return {**row, "path": alias}
        return None

    def identity(self, declaration):
        loc = self.location(declaration.get("location"))
        if not loc:
            return None
        for library, root in self.roots:
            prefix = "project/" + root + "/"
            if loc["path"].startswith(prefix):
                source = {**loc, "path": loc["path"][len(prefix):]}
                return function_id(library, source, declaration["symbol"], declaration["type"])
        return None

    def build(self, raw):
        for unit in raw.get("units", []):
            unit_id = self.alias(unit["source"])
            if not unit_id:
                continue
            self.units[unit_id] = unit
            for ast_id, decl in unit["declarations"].items():
                ident = self.identity(decl)
                if ident in self.nodes:
                    self.declared[unit_id, ast_id] = ident
                    if decl["definition"]:
                        previous = decl.get("previous")
                        while previous in unit["declarations"]:
                            self.declared[unit_id, previous] = ident
                            previous = unit["declarations"][previous].get("previous")
                        if decl["linkage"] == "external":
                            self.external[decl["symbol"]].add(ident)
            flow = unit.get("value_flow", {})
            for ast_id, slot in flow.get("slots", {}).items():
                self.slots[unit_id, ast_id] = slot
        for unit_id, unit in self.units.items():
            flow = unit.get("value_flow", {})
            for call in unit["calls"]:
                caller = self.declared.get((unit_id, call["caller"]))
                location = self.location(call["location"])
                if not caller or not call.get("site_id"):
                    continue
                row = {**call, "caller": caller, "location": location, "unit": unit_id}
                self.by_caller[caller].append(row)
                target = self.resolve(unit_id, row["callee"])
                if target.get("target_id"):
                    ident = target["target_id"]
                    local_unit = unit_id if self.nodes[ident]["linkage"] == "internal" else None
                    self.incoming[ident, local_unit].append(row)
                for arg in row.get("arguments", []):
                    self.note_address(unit_id, arg)
            for entry in flow.get("writes", []):
                key = self.slot_key(unit_id, entry["slot"])
                if key:
                    self.writes[key].append((unit_id, entry))
                elif "member" in entry["slot"]:
                    self.field_writes[entry["slot"]["member"]].append((unit_id, entry))
                self.note_address(unit_id, entry["value"])
        if raw and not self.units:
            self.index_gap = "no_parsed_translation_units"
        elif self.units and not any(unit.get("value_flow") for unit in self.units.values()):
            self.index_gap = "missing_value_flow_index"

    def note_address(self, unit, value):
        for ref in function_refs(value):
            ident = self.resolve(unit, ref).get("target_id")
            if ident:
                self.addressed.add(ident)

    def resolve(self, unit, ast_id):
        decls = self.units[unit]["declarations"]
        decl = decls.get(ast_id)
        if not decl:
            return {"kind": "unresolved", "reason": "missing_ast_declaration"}
        if decl.get("compiler_builtin"):
            return {"kind": "compiler_builtin", "name": decl["name"], "type": decl["type"]}
        cursor = ast_id
        reuse_libraries = set()
        while cursor in decls:
            target = self.declared.get((unit, cursor))
            if target and self.nodes[target]["status"] == "definition":
                return {"kind": "bound", "target_id": target}
            loc = self.location(decls[cursor].get("location"))
            if loc:
                reuse_libraries.update(library for library, root in self.roots if library != "target"
                                       and loc["path"].startswith("project/" + root + "/"))
            cursor = decls[cursor].get("previous")
        candidates = self.external[decl["symbol"]] if decl["linkage"] == "external" else set()
        compatible = {ident for ident in candidates if self.nodes[ident]["type"] == decl["type"]}
        if len(candidates) == len(compatible) == 1:
            ident, = compatible
            node = self.nodes[ident]
            if node["library"] == "target" or (not self.failed and node["library"] in reuse_libraries):
                return {"kind": "bound", "target_id": ident}
        if candidates:
            return {"kind": "unresolved", "reason": "ambiguous_declaration", "candidate_ids": sorted(candidates)}
        target = self.declared.get((unit, ast_id))
        if target and not self.failed:
            return {"kind": "bound", "target_id": target}
        libraries = [library for library, root in self.roots
                     if library != "target" and (self.alias(decl["location"]["path"]) or "").startswith("project/" + root + "/")]
        if libraries:
            return {"kind": "reuse_boundary", "library": libraries[0], "name": decl["name"], "type": decl["type"]}
        return {"kind": "external", "name": decl["name"], "type": decl["type"],
                "location": self.location(decl["location"])}

    def slot_key(self, unit, value):
        ast_id = value.get("slot")
        entry = self.slots.get((unit, ast_id))
        if not entry:
            return None
        if entry["external"]:
            return ("global", entry["name"])
        return (unit, ast_id)

    def location_for(self, ident):
        node = self.nodes[ident]
        source = node["source"]
        return {**source, "path": self.materials.alias(node["library"], source["path"])}

    def contexts(self, records):
        result = []
        for entry in records:
            result.append({**entry, "location": self.location(entry.get("location"))})
        return result

    def step(self, kind, location, **details):
        return {"kind": kind, "location": location, **details}

    def argument_sources(self, unit, ast_id, slot):
        owner = slot["caller"]
        caller = self.declared.get((unit, owner))
        params = self.units[unit]["value_flow"]["parameters"].get(owner, [])
        if not caller or ast_id not in params:
            return
        position = params.index(ast_id)
        local_unit = unit if self.nodes[caller]["linkage"] == "internal" else None
        for call in self.incoming[caller, local_unit]:
            arguments = call.get("arguments", [])
            if position < len(arguments) and arguments[position]:
                yield (call["unit"], arguments[position],
                       self.step("actual_to_formal", call["location"], parameter=slot["name"],
                                 parameter_location=self.location(slot["location"]),
                                 caller=call["caller"], site_id=call["site_id"]),
                       self.contexts(call.get("conditions", [])), call)

    @staticmethod
    def ordered_before(first, second):
        for (block, position), (later_block, later_position) in zip(first, second):
            if block != later_block:
                return False
            if position != later_position:
                return position < later_position
        return False

    def overriding_write(self, key, at):
        if len(key) != 2 or key[0] == "global" or key[0] != at["unit"]:
            return None
        unit, ast_id = key
        slot = self.slots[unit, ast_id]
        owner = slot["caller"]
        use_order = at.get("order", [])
        if (not use_order or not owner or owner in self.units[unit]["value_flow"].get("unordered", [])
                or self.declared.get((unit, owner)) != at["caller"]):
            return None
        candidates = []
        for _, entry in self.writes[key]:
            order = entry.get("order", [])
            if (entry.get("definite") and entry["caller"] == owner and 0 < len(order) <= len(use_order)
                    and order[:-1] == use_order[:len(order) - 1]
                    and self.ordered_before(order, use_order)):
                candidates.append(order)
        return max(candidates, key=lambda order: (len(order), order[-1][1]), default=None)

    def inputs(self, unit, value, at):
        key = self.slot_key(unit, value)
        if not key:
            return
        overriding = self.overriding_write(key, at)
        for source_unit, entry in self.writes[key]:
            loc = self.location(entry["location"])
            if not self.may_precede(source_unit, entry, loc, at):
                continue
            if overriding and self.ordered_before(entry.get("order", []), overriding):
                continue
            owner = self.declared.get((source_unit, entry["caller"]))
            yield (source_unit, entry["value"], self.step(entry["kind"], loc, caller=owner),
                   self.contexts(entry["conditions"]), self.use_context(source_unit, entry, loc))
        ast_id = value["slot"]
        slot = self.slots[unit, ast_id]
        if slot["kind"] == "parameter" and not overriding:
            yield from self.argument_sources(unit, ast_id, slot)

    def may_precede(self, unit, entry, loc, at):
        owner = self.declared.get((unit, entry["caller"]))
        use = at["location"]
        return not (unit == at["unit"] and loc and use and owner == at["caller"] and loc["path"] == use["path"]
                    and (loc["line"], loc["column"]) > (use["line"], use["column"]))

    def use_context(self, unit, entry, loc):
        return {"caller": self.declared.get((unit, entry["caller"])), "location": loc,
                "unit": unit, "order": entry.get("order", [])}

    def object_sources(self, unit, value, at, scan, seen=frozenset()):
        if not scan():
            return
        key = self.slot_key(unit, value)
        if key:
            yield key, [], []
            if key not in seen and len(seen) < 6:
                for src, other, step, conditions, context in self.inputs(unit, value, at):
                    for identity, steps, guards in self.object_sources(src, other, context, scan, seen | {key}):
                        yield identity, [step, *steps], [*conditions, *guards]
        elif "member" in value:
            for identity, steps, guards in self.object_sources(unit, value["base"], at, scan, seen):
                yield (*identity, value["member"]), steps, guards

    def member_inputs(self, unit, value, at, scan):
        name = value["member"]
        objects = list(self.object_sources(unit, value["base"], at, scan))
        for source_unit, entry in self.field_writes[name]:
            if not scan():
                return
            loc = self.location(entry["location"])
            if not self.may_precede(source_unit, entry, loc, at):
                continue
            step = self.step(entry["kind"], loc, member=name,
                             caller=self.declared.get((source_unit, entry["caller"])))
            context = self.use_context(source_unit, entry, loc)
            origins = list(self.object_sources(source_unit, entry["slot"]["base"], context, scan))
            for ident, steps, guards in objects:
                for other, origin, conditions in origins:
                    if ident == other:
                        yield (source_unit, entry["value"], [*steps, *origin, step],
                               [*guards, *conditions, *self.contexts(entry["conditions"])], context)

    def runtime_slot(self, unit, value, at):
        if "member" in value:
            return self.runtime_slot(unit, value["base"], at)
        slot = self.slots.get((unit, value.get("slot")))
        if slot:
            owner = self.declared.get((unit, slot["caller"]))
            if slot["external"] or (slot["kind"] == "parameter" and owner and
                    (self.nodes[owner]["linkage"] == "external" or owner in self.addressed) and
                    not self.overriding_write((unit, value["slot"]), at)):
                return self.step("runtime_input", self.location(slot["location"]), name=slot["name"])
        return None

    def trace(self, call):
        location = call["location"]
        initial = self.step("call", location, expression=call.get("expression"))
        spelling = self.location(call.get("spelling"))
        if call.get("spelling") and (spelling is None or spelling != location):
            initial["spelling"] = spelling
        conditions = self.contexts(call.get("conditions", []))
        scanned = 0

        def scan():
            nonlocal scanned
            scanned += 1
            return scanned <= 160

        def record(outcome, chain, condition):
            states = {}
            for row in condition:
                loc = row["location"]
                if loc:
                    key = (loc["path"], loc["line"], loc["column"], row["expression"])
                    if key in states and states[key] != row["value"]:
                        return
                    states[key] = row["value"]
            row = {"site_id": call["site_id"], "location": location,
                   "translation_unit": call["unit"], "expression": call.get("expression"),
                   "binding_kind": "direct" if call["callee"] else "indirect_bound",
                   **outcome, "chain": chain, "conditions": unique(condition)}
            ident = hashlib.sha256(json.dumps(row, sort_keys=True, ensure_ascii=False).encode()).hexdigest()
            yield {**row, "trace_id": "trace-" + ident[:24]}

        def bind(unit, value, chain, guards, seen, at):
            if not scan() or len(seen) >= 12:
                yield from record({"kind": "analysis_gap", "reason": "value_flow_scan_limit"}, chain, guards)
                return
            if "function" in value:
                resolved = self.resolve(unit, value["function"])
                target = resolved.get("target_id")
                if target:
                    node = self.nodes[target]
                    resolved["kind"] = "reuse_boundary" if node["library"] != "target" else "bound"
                    resolved["name"] = node["name"]
                    resolved["library"] = node["library"]
                    chain = [*chain, self.step("definition" if node["status"] == "definition" else "declaration",
                                                self.location_for(target), function_id=target)]
                yield from record(resolved, chain, guards)
            elif "choices" in value:
                for option in value["choices"]:
                    yield from bind(unit, option["value"], chain,
                                    [*guards, *self.contexts([option["condition"]])], seen, at)
            elif "member" in value:
                branches = self.member_inputs(unit, value, at, scan)
                found = False
                for src, item, steps, conditions, context in branches:
                    found = True
                    yield from bind(src, item, [*chain, *steps], [*guards, *conditions], seen,
                                    context)
                runtime = self.runtime_slot(unit, value, at)
                if runtime:
                    yield from record({"kind": "runtime_source", "reason": "field_supplied_at_runtime"},
                                      [*chain, runtime], guards)
                elif not found or scanned > 160:
                    yield from record({"kind": "analysis_gap", "reason": "member_origin_unresolved",
                                       "member": value["member"]}, chain, guards)
            elif "slot" in value:
                key = self.slot_key(unit, value)
                if not key or key in seen:
                    yield from record({"kind": "analysis_gap", "reason": "value_origin_unresolved"}, chain, guards)
                    return
                branches = list(self.inputs(unit, value, at))
                for src, item, step, conditions, context in branches:
                    yield from bind(src, item, [*chain, step], [*guards, *conditions], seen | {key},
                                    context)
                runtime = self.runtime_slot(unit, value, at)
                if runtime:
                    yield from record({"kind": "runtime_source", "reason": "value_supplied_at_runtime"},
                                      [*chain, runtime], guards)
                elif not branches:
                    yield from record({"kind": "analysis_gap", "reason": "value_origin_unresolved"}, chain, guards)
            else:
                reason = value.get("gap", "unsupported_expression")
                kind = "runtime_source" if reason == "runtime_call_result" else "analysis_gap"
                yield from record({"kind": kind, "reason": reason}, chain, guards)

        values = call.get("value")
        return unique(bind(call["unit"], values, [initial], conditions, frozenset(), call)) if values else []

    def sites(self, caller):
        grouped = defaultdict(list)
        for call in self.by_caller[caller]:
            grouped[call["site_id"]].append(call)
        return dict(grouped)
