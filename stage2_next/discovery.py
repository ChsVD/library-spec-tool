"""Supplement call sites from the stage-one index and source evidence."""
from collections import defaultdict
from hashlib import sha256 as bytes_sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from stage1.graph import build_graph
from stage1.inputs import sha256
from stage1.value_flow import function_refs

from .exchange import ExchangeFailure, request
from .inputs import digest
from .preprocessing import empty_statements


PROMPT = """Check open call sites of the current function under the recorded configuration.
Use get_compilation_context with path to inspect a translation unit, or cursor to list more units.
Use known calls as given. For a missing binding identify an existing function ID and cite the actual
declaration or value flow. A matching name or signature alone is insufficient. A branch with an
unknown callback stays open even when another target is known. Without evidence that a source macro
is active or empty, keep the site open. verified_no_call lists statements that preprocessing
proved leave only a semicolon under the recorded configuration. Do not propose targets for those sites.
Only use no_call when the site has that machine proof. Only read source that could change the result.
Return finish with report {source_candidates:[{site_id,callee,binding_kind,condition,reason,evidence,
binding_evidence}],site_results:[{site_id,status,reason,evidence}],function_coverage:{status,reason,
evidence}}. Use binding_kind direct or indirect_bound, site status complete, partial, unresolved
or no_call,
and coverage status complete or unverified. If a site was not listed, give location {path,line,column}
instead of site_id. Evidence is {path,start,end} previously delivered, "body" for the delivered
function body, or "L<number>" for a delivered caller line. Cite the call, the target declaration,
and separate evidence connecting them. References in binding_evidence do not need to be repeated in evidence.
Leave a missing target or unavailable configuration open.
Complete function coverage means all call sites were enumerated; it does not imply binding all
targets. Include empty arrays when there are no source candidates or site results."""


CLOSED = {"complete", "no_call"}


def location(path, source):
    return {"path": path, **{key: source[key] for key in ("line", "column") if key in source}}


def position(loc):
    return (loc.get("path"), loc.get("line"), loc.get("column"))


def reference(ref):
    return {key: ref[key] for key in ("path", "start", "end")}


def covers(ref, loc):
    return (ref["path"] == loc.get("path") and type(loc.get("line")) is int
            and ref["start"] <= loc["line"] <= ref["end"])


def at(loc):
    return {"path": loc["path"], "start": loc["line"], "end": loc["line"]}


def scan(data):
    """Enumerate original C expressions. The index, not the parser, supplies configuration."""
    from tree_sitter import Language, Parser
    import tree_sitter_c

    root = Parser(Language(tree_sitter_c.language())).parse(data).root_node
    calls, errors, pending = [], [], [root]
    while pending:
        node = pending.pop()
        if node.type == "call_expression":
            expression = node.child_by_field_name("function")
            if expression:
                row, byte_column = node.start_point
                start = node.start_byte - byte_column
                column = len(data[start:node.start_byte].decode("utf-8", errors="replace")) + 1
                calls.append([row + 1, column, expression.text.decode("utf-8", errors="replace")])
        if node.is_error or node.is_missing:
            errors.append([node.start_point.row + 1, node.end_point.row + 1])
        pending.extend(reversed(node.named_children))
    return calls, errors


def source_syntax(path, expected):
    data = path.read_bytes()
    if bytes_sha256(data).hexdigest() != expected:
        raise ValueError(f"source changed before call enumeration: {path.name}")
    try:
        return scan(data)
    except ImportError:
        root = Path(__file__).resolve().parents[1]
        python = Path(os.environ.get("LST_DEPS_ROOT", root)) / ".venv-graph/bin/python"
        if python.is_file():
            try:
                proc = subprocess.run([str(python), "-m", "stage2_next.discovery"], cwd=root,
                                      input=data, capture_output=True, check=True, timeout=30)
                return json.loads(proc.stdout)
            except (OSError, subprocess.SubprocessError, ValueError):
                pass
    return [], None


def indexed_alternatives(value, guards=()):
    if value:
        for branch in value.get("choices", ()):
            condition = branch["condition"]
            expression = condition.get("expression")
            guard = (expression if condition.get("value") else f"!({expression})") if expression else ""
            yield from indexed_alternatives(branch["value"], (*guards, guard) if guard else guards)
        if "choices" not in value:
            for target in function_refs(value):
                yield target, " && ".join(guards) if guards else "该调用使用此函数值时"


def stage1_index(materials):
    """Use the existing Stage 1 resolver for indexed declaration identities."""
    provenance = materials.stage1.get("provenance", {})
    name = provenance.get("value_flow_index")
    if not isinstance(name, str) or Path(name).name != name:
        return {}, {}, {}, "missing_translation_unit_index"
    try:
        path = (materials.root / name).resolve(strict=True)
        expected = provenance.get("value_flow_index_sha256")
        if not path.is_relative_to(materials.root.resolve()) or not expected or sha256(path) != expected:
            raise ValueError("index snapshot digest could not be verified")
        with path.open(encoding="utf-8") as stream:
            head = json.loads(stream.readline())
            project = Path(head["project"])
            if head["schema_version"] != 1 or not project.is_absolute():
                raise ValueError("unsupported value-flow index")
            units = [json.loads(line) for line in stream]
        # Let Stage 1 resolve concrete function alternatives in an indexed expression.
        # Keep the original indirect site, which may also have runtime alternatives.
        indirect = defaultdict(lambda: defaultdict(list))
        for unit in units:
            confirmed_refs = []
            for call in unit["calls"]:
                if not call["callee"]:
                    for target, condition in indexed_alternatives(call.get("value")):
                        declaration = unit["declarations"].get(target)
                        if declaration and call.get("site_id"):
                            indirect[call["site_id"]][declaration.get("symbol")].append(condition)
                            confirmed_refs.append({**call, "callee": target})
            unit["calls"].extend(confirmed_refs)
        copies = {library: project / root for library, root in materials.sources.items()}
        failed = {str(copies[row["library"]] / row["path"])
                  for row in materials.stage1.get("coverage", {}).get("translation_units", ())
                  if row["status"] != "parsed"}
        raw = {"units": units, "functions": [], "edges": [], "indirect_sites": []}
        graph = build_graph(raw, project, copies, failed)
        calls = defaultdict(list)
        for edge in graph["edges"].values():
            calls[edge["caller"]].append(edge)
        gaps = defaultdict(list)
        for row in graph["analysis_gaps"]:
            gaps[row["caller"]].append(row)
        return calls, gaps, {key: dict(value) for key, value in indirect.items()}, None
    except (OSError, ValueError, KeyError, TypeError):
        return {}, {}, {}, "unavailable_translation_unit_index"


class Discovery:
    def __init__(self, task, nodes, materials):
        self.caller = task["function_id"]
        self.nodes, self.materials, self.outgoing = nodes, materials, task["outgoing"]
        self.source = self.node_location(self.caller)
        self.body = materials.read(self.source["path"], self.source["line"], self.source["end_line"], exact=True)
        self.sites, self.proposals = {}, {}
        self.coverage = False
        if not hasattr(materials, "_discovery_index"):
            materials._discovery_index = stage1_index(materials)
        index, indexed_gaps, indirect, self.warning = materials._discovery_index
        for call in self.outgoing.values():
            loc = location(call["location"].get("path"), call["location"])
            site = call["detail"].get("site_id") if call.get("detail") else None
            row = self.site(loc, site or call["location"].get("site_id"))
            if call["kind"] == "unresolved" or call.get("detail", {}).get("source_kind") in ("candidate", "indirect_candidate"):
                row["open"] = True
            else:
                row["known"] = True
            if call["kind"] == "external":
                row["keep_external_call"] = True
        for gap in indexed_gaps.get(self.caller, ()):
            original = gap["location"]
            loc = location(materials.alias(nodes[self.caller]["library"], original["path"]), original)
            row = self.site(loc, original.get("site_id"))
            row.update(open=True, reason=gap["reason"])
        for row in self.sites.values():
            known = row.pop("known", False)
            pending = row.pop("open", False)
            if known:
                row.update(status="partial" if pending else "complete",
                           reason="当前资料仍有未决目标。" if pending else "阶段一已确认该调用位置。")
        for edge in index.get(self.caller, ()):
            if edge["callee"] not in nodes:
                continue
            for call in edge["callsites"]:
                if call["kind"] == "direct":
                    self.add_indexed_call(edge["callee"], call, indirect)
        if not hasattr(materials, "_discovery_syntax"):
            materials._discovery_syntax = {}
        path = self.source["path"]
        if path not in materials._discovery_syntax:
            materials.lines(path)
            materials._discovery_syntax[path] = source_syntax(materials.paths[path], materials.digests[path])
        calls, errors = materials._discovery_syntax[path]
        begin, end = self.body["start"], self.body["end"]
        compiled_lines = {row["location"].get("line") for row in self.sites.values()
                          if row["location"].get("path") == path}
        eligible = {line for line, _, _ in calls if begin <= line <= end and line not in compiled_lines
                    and errors is not None and not any(first <= line <= last for first, last in errors)}
        empty = empty_statements(materials, nodes[self.caller], path, calls, eligible) if eligible else {}
        for line, column, expr in calls:
            if begin <= line <= end:
                loc = {"path": path, "line": line, "column": column}
                existing = [row for row in self.sites.values() if position(row["location"]) == position(loc)]
                for row in existing or [self.site(loc)]:
                    row["expression"] = expr
                    if proof := empty.get((line, column)):
                        row.update(status="no_call", reason="记录配置下宏展开为空，当前语句无调用。",
                                   evidence=[at(loc), proof["definition"]], preprocessing=proof)
        if self.warning is None and errors is not None and not any(a <= end and b >= begin for a, b in errors):
            self.coverage = True

    def node_location(self, ident):
        node = self.nodes[ident]
        source = node["source"]
        return {**source, "path": self.materials.alias(node["library"], source["path"])}

    def site_key(self, loc):
        keys = [key for key, row in self.sites.items() if position(row["location"]) == position(loc)]
        return keys[0] if len(keys) == 1 else "source-" + digest([self.caller, loc])[:24]

    def site(self, loc, key=None):
        return self.sites.setdefault(key or self.site_key(loc), {
            "location": loc, "status": "unresolved", "reason": "当前资料不足以确认目标。", "evidence": []})

    def add_indexed_call(self, callee, call, indirect):
        path = self.materials.alias(self.nodes[self.caller]["library"], call["path"])
        loc = location(path, call)
        if not covers(self.body, loc) or type(loc.get("column")) is not int or loc["column"] < 1:
            return
        key = call.get("site_id") or self.site_key(loc)
        source_key = self.site_key(loc)
        source_row = self.sites.get(source_key)
        if key not in self.sites and source_row is not None and source_key.startswith("source-"):
            # Stage-one records without an identity can be matched at a unique position.
            if source_row["status"] == "complete" and self.known(callee, loc):
                return
            self.sites[key] = self.sites.pop(source_key)
        row = self.site(loc, key)
        refs = [at(loc), at(self.node_location(callee))]
        for ref in refs:
            self.materials.read(**ref, exact=True)
        alternatives = indirect.get(key, {}).get(self.nodes[callee].get("symbol"), ())
        runtime = bool(alternatives)
        kind = "indirect_bound" if runtime else "direct"
        condition = " || ".join(dict.fromkeys(alternatives)) if runtime else "到达该调用"
        if not self.known(callee, loc):
            self.proposals[key, callee] = self.binding(
                key, callee, loc, kind, condition,
                "阶段一索引标识该声明。", refs)
        if runtime or row["status"] != "complete":
            row.update(status="partial" if runtime else "complete", evidence=refs,
                       reason="索引已确认部分目标，其他值来源尚未证实。" if runtime else "索引确认该声明绑定。")
            if runtime:
                row["indexed_indirect"] = True

    def known(self, callee, loc):
        return any(row["callee"] == callee and position(row["location"]) == position(loc)
                   and row.get("detail", {}).get("source_kind") not in ("candidate", "indirect_candidate")
                   for row in self.outgoing.values())

    def binding(self, key, callee, loc, kind, condition, reason, evidence):
        return {"caller": self.caller, "callee": callee, "site_id": key, **loc, "binding_kind": kind,
                "condition": condition, "reason": reason, "evidence": evidence}

    def initial(self, max_chars):
        snippets, candidates = [], {}
        pending = {key: row for key, row in self.sites.items() if row["status"] not in CLOSED}
        names = {row.get("expression") for row in pending.values()}
        budget = max_chars // 12
        for ident, node in self.nodes.items():
            if node["name"] not in names or node["status"] not in ("definition", "reference_declaration"):
                continue
            loc = self.node_location(ident)
            if loc["path"] not in self.materials.paths:
                continue
            ref = self.materials.read(**at(loc), exact=True)
            size = len(json.dumps(ref, ensure_ascii=False))
            if budget < size:
                continue
            budget -= size
            snippets.append(ref)
            candidates[ident] = {"name": node["name"], "source": location(loc["path"], loc)}
        return pending, candidates, snippets

    def check_evidence(self, refs, delivered):
        if not isinstance(refs, list) or not refs:
            raise ValueError("source evidence must be nonempty")
        result = []
        for row in refs:
            if row == "body":
                row = reference(self.body)
            elif isinstance(row, str) and re.fullmatch(r"L\d+", row):
                row = at({"path": self.source["path"], "line": int(row[1:])})
            if (not isinstance(row, dict) or not isinstance(row.get("path"), str)
                    or type(row.get("start")) is not int or type(row.get("end")) is not int
                    or not 1 <= row["start"] <= row["end"]):
                raise ValueError("invalid source interval")
            high = row["start"] - 1
            for item in sorted(delivered, key=lambda x: x["start"]):
                if item["path"] == row["path"] and item["start"] <= high + 1:
                    high = max(high, item["end"])
            if high < row["end"]:
                raise ValueError("source evidence was not delivered")
            result.append(reference(row))
        return result

    def report_site(self, item, sites, delivered):
        if not isinstance(item, dict):
            raise ValueError("expected a call-site object")
        key = item.get("site_id")
        if isinstance(key, str) and key in sites:
            return key
        loc = item.get("location")
        if (not isinstance(loc, dict) or loc.get("path") != self.source["path"]
                or type(loc.get("line")) is not int or type(loc.get("column")) is not int
                or loc["column"] < 1 or not covers(self.body, loc)):
            raise ValueError("supply a known site ID or a location inside the function")
        self.check_evidence([at(loc)], delivered)
        key = self.site_key(loc)
        sites.setdefault(key, {"location": location(loc["path"], loc), "status": "unresolved",
                               "reason": "调用位置已报告，目标尚待核对。", "evidence": []})
        return key

    def candidate(self, item, site, delivered):
        callee, kind = item.get("callee"), item.get("binding_kind")
        decl = self.nodes.get(callee) if isinstance(callee, str) else None
        loc = site["location"]
        if (not decl or decl["status"] not in ("definition", "reference_declaration")
                or kind not in ("direct", "indirect_bound")):
            raise ValueError("candidate requires an identified target and supported binding kind")
        target = self.node_location(callee)
        refs = self.check_evidence(item.get("evidence"), delivered)
        connection = self.check_evidence(item.get("binding_evidence"), delivered)
        refs.extend(ref for ref in connection if ref not in refs)
        if not any(covers(ref, loc) for ref in refs):
            raise ValueError("candidate evidence must cover the call site")
        if not any(covers(ref, target) for ref in refs):
            raise ValueError("candidate evidence must cover the target declaration")
        if callee != self.caller and not any(
            ref["path"] != target["path"] or ref["start"] < target["line"] or ref["end"] > target["end_line"]
            for ref in connection
        ):
            raise ValueError("cite binding evidence outside the target definition")
        if kind == "direct":
            caller = self.nodes[self.caller]
            line = self.materials.read(**at(loc))["text"][loc["column"] - 1:]
            name = decl.get("symbol", decl["name"])
            if not re.match(re.escape(name) + r"(?:\s*\(|\s*$)", line):
                raise ValueError("direct binding does not match its call expression")
            if decl.get("linkage") == "internal" and loc["path"] != target["path"] and not any(
                    unit in caller.get("translation_units", ()) for unit in decl.get("translation_units", ())):
                raise ValueError("internal declaration is outside the caller translation units")
        condition, reason = item.get("condition"), item.get("reason")
        if any(not isinstance(field, str) or not field.strip() for field in (condition, reason)):
            raise ValueError("candidate requires a condition and reason")
        return callee, kind, condition, reason, refs, connection

    def validate(self, report, delivered):
        if not isinstance(report, dict):
            raise ValueError("discovery report must be an object")
        sites = {key: row.copy() for key, row in self.sites.items()}
        proposals = self.proposals.copy()
        for field in ("source_candidates", "site_results"):
            if not isinstance(report.get(field, []), list):
                raise ValueError(f"{field} must be a list")
        for item in report.get("source_candidates", ()):
            key = self.report_site(item, sites, delivered)
            row = sites[key]
            if row["status"] == "no_call":
                raise ValueError("preprocessing proved that this site has no call")
            callee, kind, condition, reason, refs, connect = self.candidate(item, row, delivered)
            if (key, callee) not in proposals and not self.known(callee, row["location"]):
                proposals[key, callee] = {**self.binding(key, callee, row["location"], kind, condition, reason, refs),
                                         "binding_evidence": connect}
                if row["status"] == "unresolved":
                    row.update(status="partial", evidence=refs, reason="已确认部分目标。")
        for item in report.get("site_results", ()):
            key = self.report_site(item, sites, delivered)
            row = sites[key]
            status, reason = item.get("status"), item.get("reason")
            if status == "no_call" and row["status"] != "no_call":
                raise ValueError("no_call requires a matching preprocessing proof")
            if row["status"] in CLOSED:
                continue
            refs = self.check_evidence(item.get("evidence"), delivered)
            if (status not in ("complete", "partial", "unresolved")
                    or not isinstance(reason, str) or not reason.strip()
                    or not any(covers(ref, row["location"]) for ref in refs)):
                raise ValueError("invalid site status, reason or call evidence")
            if status == "complete" and not any(proposal_site == key for proposal_site, _ in proposals):
                raise ValueError("site completion requires a confirmed target")
            if status == "complete" and row.get("indexed_indirect"):
                status = "partial"
                reason = f"{reason} 索引中其余值来源仍未确认。"
            row.update(status=status, evidence=refs, reason=reason)
        complete = self.coverage
        if row := report.get("function_coverage"):
            if row.get("status") not in ("complete", "unverified"):
                raise ValueError("invalid function coverage")
            refs = self.check_evidence(row.get("evidence"), delivered)
            complete = row["status"] == "complete"
            if complete:
                self.check_evidence(["body"], refs)
        return self.result(sites, proposals, complete)

    def result(self, sites=None, proposals=None, coverage=None, error=None):
        sites = self.sites if sites is None else sites
        proposals = self.proposals if proposals is None else proposals
        coverage = self.coverage if coverage is None else coverage
        gaps = [{"caller": self.caller, "site_id": key, "kind": "unresolved", "location": row["location"],
                 "reason": row["reason"], "evidence": row["evidence"]}
                for key, row in sites.items() if row["status"] not in CLOSED]
        if not coverage or error:
            gaps.append({"caller": self.caller, "site_id": None, "kind": "analysis_gap", "location": self.source,
                         "reason": str(error) if error else "function_coverage_unverified", "evidence": []})
        return {"proposals": list(proposals.values()), "gaps": gaps, "sites": sites,
                "function_coverage": {"status": "complete" if coverage else "unverified",
                                     "evidence": [reference(self.body)] if coverage else []},
                "material_warnings": [{"reason": self.warning}] if self.warning else [], "telemetry": []}


def discover(task, nodes, materials, factory, guide, timeout, max_chars, *, on_action=None):
    session = Discovery(task, nodes, materials)
    pending, candidates, snippets = session.initial(max_chars)
    if not pending and session.coverage:
        return session.result()
    ident = task["function_id"]
    node = nodes[ident]
    packet = {"task": {"kind": "discover", "function_id": ident, "task_id": task.get("task_id")},
              "function": materials.function(node), "source": session.body,
              "known_calls": [{key: row[key] for key in ("callee", "kind", "location")} for row in task["outgoing"].values()],
              "open_sites": pending, "definition_candidates": candidates, "source_hints": snippets,
              "verified_no_call": {key: row for key, row in session.sites.items() if row["status"] == "no_call"},
              "configuration": materials.stage1.get("configuration"),
              "compile_arguments": materials.compilation(node),
              "index_status": session.warning or "available"}
    try:
        result, telemetry = request(factory("edge", ident), PROMPT, packet, materials, session.validate,
                                    timeout=timeout, max_chars=max_chars, initial_reads=[session.body, *snippets],
                                    allowed_paths=[path for path in materials.paths if path.startswith("project/")],
                                    tools={"get_compilation_context": lambda action: materials.compilation_detail(node, action)},
                                    on_action=on_action)
    except ExchangeFailure as exc:
        result = session.result(error=exc)
        telemetry = getattr(exc, "telemetry", {"error": str(exc)})
    return {**result, "telemetry": [{"role": "edge", **telemetry}]}


if __name__ == "__main__":
    json.dump(scan(sys.stdin.buffer.read()), sys.stdout, ensure_ascii=False)
