"""Supplement call sites from the stage-one index and source evidence."""
from collections import Counter, defaultdict
from copy import deepcopy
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
known_calls preserves call details. Its kind (internal/reuse/external) describes the library boundary,
not binding certainty. A detail.source_kind of candidate or indirect_candidate is still unconfirmed.
definition_candidates maps target IDs to declarations; inclusion does not prove a binding or exhaust
the possible targets. Use confirmed calls as given. For a missing binding identify an existing function ID and cite the actual
declaration or value flow. A matching name or signature alone is insufficient. A branch with an
unknown callback stays open even when another target is known. Without evidence that a source macro
is active or empty, keep the site open. verified_no_call lists statements that preprocessing
proved leave only a semicolon under the recorded configuration. Do not propose targets for those sites.
Only use no_call when the site has that machine proof. Only read source that could change the result.
Return finish with report {source_candidates:[{site_id,callee,binding_kind,condition,reason,evidence,
binding_evidence,context_id}],site_results:[{site_id,status,reason,evidence,context_id}],function_coverage:{status,reason,
evidence}}. Use binding_kind direct or indirect_bound, site status complete, partial, unresolved
or no_call,
and coverage status complete or unverified. If a site was not listed, give location {path,line,column}
instead of site_id. Evidence is {path,start,end} previously delivered, "body" for the delivered
function body, or "L<number>" for a delivered caller line. Cite the call, the target declaration,
and separate evidence connecting them. References in binding_evidence do not need to be repeated in evidence.
For a site with multiple compilation contexts, cite the context_id in each candidate and each
site result. Complete a context only with evidence that accounts for all targets there. A result for
one context cannot complete a different context. Omit context_id for an unambiguous source-only
site. Leave a missing target or unavailable configuration open.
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
                proc = subprocess.run([str(python), "-m", "stage2.discovery"], cwd=root,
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
        # Carry the context through Stage 1's declaration resolver. A site ID
        # intentionally identifies the same source call across translation units.
        counts = Counter(unit["source"] for unit in units)
        for unit in units:
            source = unit["source"]
            alias = "project/" + Path(source).relative_to(project).as_posix()
            command = materials.compile_records.get(alias)
            context = {"translation_unit": alias, "compile_command_sha256": digest(command) if command else None,
                       "ambiguous": counts[source] > 1 or alias in materials.ambiguous}
            confirmed_refs = []
            for call in unit["calls"]:
                call["location"]["compilation_context"] = context
                if not call["callee"]:
                    for target, condition in indexed_alternatives(call.get("value")):
                        if target in unit["declarations"]:
                            loc = {**call["location"], "indirect_condition": condition}
                            confirmed_refs.append({**call, "callee": target, "location": loc})
            unit["calls"].extend(confirmed_refs)
        copies = {library: project / root for library, root in materials.sources.items()}
        failed = {str(copies[row["library"]] / row["path"])
                  for row in materials.stage1.get("coverage", {}).get("translation_units", ())
                  if row["status"] != "parsed"}
        raw = {"units": units, "functions": [], "edges": [], "indirect_sites": []}
        graph = build_graph(raw, project, copies, failed)
        calls, gaps = defaultdict(list), defaultdict(list)
        for edge in graph["edges"].values():
            calls[edge["caller"]].append(edge)
        for row in graph["analysis_gaps"]:
            gaps[row["caller"]].append(row)
        indexed_units = {ident: set(materials.compilation_units(node)) for ident, node in graph["nodes"].items()}
        return calls, gaps, indexed_units, None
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
        index, indexed_gaps, indexed_units, self.warning = materials._discovery_index
        self.units = materials.compilation_units(nodes[self.caller])
        self.missing_units = set(self.units) - indexed_units.get(self.caller, set())
        self.baseline_gaps = defaultdict(list)
        if not hasattr(materials, "_baseline_discovery_gaps"):
            materials._baseline_discovery_gaps = defaultdict(list)
            for gap in materials.stage1["graph"].get("analysis_gaps", ()):
                materials._baseline_discovery_gaps[gap["caller"]].append(gap)
        for call in self.outgoing.values():
            loc = location(call["location"].get("path"), call["location"])
            site = call["detail"].get("site_id") if call.get("detail") else None
            row = self.site(loc, site or call["location"].get("site_id"))
            if call["kind"] == "unresolved" or call.get("detail", {}).get("source_kind") in ("candidate", "indirect_candidate"):
                row["stage1_pending"] = True
            else:
                row["known_target"] = True
            if call["kind"] == "external":
                row["keep_external_call"] = True
        indexed_reasons = defaultdict(set)
        for gap in indexed_gaps.get(self.caller, ()):
            original = gap["location"]
            loc = location(materials.alias(nodes[self.caller]["library"], original["path"]), original)
            key = original.get("site_id") or self.site_key(loc)
            row = self.indexed_site(loc, key)
            indexed_reasons[key].add(gap["reason"])
            context = self.context(row, original["compilation_context"])
            context.update(status="unresolved", reason=gap["reason"])
        for edge in index.get(self.caller, ()):
            if edge["callee"] not in nodes:
                continue
            for call in edge["callsites"]:
                if call["kind"] == "direct":
                    self.add_indexed_call(edge["callee"], call)
        for gap in materials._baseline_discovery_gaps[self.caller]:
            original = gap["location"]
            loc = location(materials.alias(nodes[self.caller]["library"], original["path"]), original)
            key = original.get("site_id") or self.site_key(loc)
            self.baseline_gaps[key].append(digest(gap))
            row = self.site(loc, key)
            row["stage1_pending"] = True
            if self.missing_units or gap.get("reason") not in indexed_reasons[key]:
                row["unattributed_gap"] = True
        for row in self.sites.values():
            contexts = row.get("contexts", {})
            pending = row.pop("stage1_pending", False)
            known = row.pop("known_target", False)
            if pending and not any(ctx["status"] != "complete" for ctx in contexts.values()):
                # A Stage 1 gap with no matching unresolved indexed observation
                # is never closed by an indexed target in a different context.
                row["unattributed_gap"] = True
            self.update_site(row, known)
        for binding in self.proposals.values():
            conditions = sorted({condition for values in binding["context_conditions"].values() for condition in values})
            binding["condition"] = " || ".join(conditions)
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

    def indexed_site(self, loc, key):
        source_key = self.site_key(loc)
        if not key:
            return self.site(loc, source_key)
        if key not in self.sites and source_key.startswith("source-") and source_key in self.sites:
            # Stage-one records without an identity can match a unique position.
            self.sites[key] = self.sites.pop(source_key)
        return self.site(loc, key)

    @staticmethod
    def context(row, description):
        key = "context-" + digest(description)[:24]
        return row.setdefault("contexts", {}).setdefault(
            key, {**description, "status": "complete", "targets": []})

    @staticmethod
    def update_site(row, known=False):
        contexts = row.get("contexts", {})
        known = known or any(ctx["targets"] for ctx in contexts.values())
        pending = row.get("unattributed_gap") or any(
            ctx["ambiguous"] or ctx["status"] != "complete" for ctx in contexts.values())
        if known:
            row.update(status="partial" if pending else "complete",
                       reason="部分编译上下文仍有未决目标。" if pending else "已确认该调用位置的目标。")

    def add_indexed_call(self, callee, call):
        path = self.materials.alias(self.nodes[self.caller]["library"], call["path"])
        loc = location(path, call)
        if not covers(self.body, loc) or type(loc.get("column")) is not int or loc["column"] < 1:
            return
        key = call.get("site_id") or self.site_key(loc)
        row = self.indexed_site(loc, key)
        context = self.context(row, call["compilation_context"])
        if callee not in context["targets"]:
            context["targets"] = sorted([*context["targets"], callee])
        condition = call.get("indirect_condition")
        if condition:
            context.update(status="partial", reason="索引确认了部分可能的目标。")
        refs = [at(loc), at(self.node_location(callee))]
        for ref in refs:
            self.materials.read(**ref, exact=True)
        row["evidence"] = list({(ref["path"], ref["start"], ref["end"]): ref
                                for ref in [*row["evidence"], *refs]}.values())
        if not self.known(callee, loc):
            kind = "indirect_bound" if condition else "direct"
            binding = self.proposals.setdefault((key, callee), self.binding(
                key, callee, loc, kind, condition or "到达该调用", "阶段一索引标识该声明。", refs))
            context_id = "context-" + digest(call["compilation_context"])[:24]
            conditions = binding.setdefault("context_conditions", {}).setdefault(context_id, [])
            value = condition or "到达该调用"
            if value not in conditions:
                conditions.append(value)
                conditions.sort()
            if condition:
                binding["binding_kind"] = "indirect_bound"

    def known(self, callee, loc):
        return any(row["callee"] == callee and position(row["location"]) == position(loc)
                   and row.get("detail", {}).get("source_kind") not in ("candidate", "indirect_candidate")
                   for row in self.outgoing.values())

    def binding(self, key, callee, loc, kind, condition, reason, evidence):
        return {"caller": self.caller, "callee": callee, "site_id": key, **loc, "binding_kind": kind,
                "condition": condition, "reason": reason, "evidence": evidence}

    def initial(self):
        snippets, candidates = [], {}
        pending = {key: row for key, row in self.sites.items() if row["status"] not in CLOSED}
        names = {row.get("expression") for row in pending.values()}
        positions = {position(row["location"]) for row in pending.values()}
        target_ids = set()
        for call in self.outgoing.values():
            if position(call["location"]) in positions:
                if call.get("callee"):
                    target_ids.add(call["callee"])
                target_ids.update(call.get("detail", {}).get("candidate_ids", []))
        target_ids.update(row["callee"] for row in self.proposals.values()
                          if position(row) in positions)
        for ident, node in self.nodes.items():
            if ((ident not in target_ids and node["name"] not in names)
                    or node["status"] not in ("definition", "reference_declaration")):
                continue
            loc = self.node_location(ident)
            if loc["path"] not in self.materials.paths:
                continue
            ref = self.materials.read(**at(loc), exact=True)
            snippets.append(ref)
            candidates[ident] = {"name": node["name"], "symbol": node.get("symbol", node["name"]),
                                 "type": node.get("type"), "linkage": node.get("linkage"),
                                 "status": node["status"], "source": location(loc["path"], loc)}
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

    def report_context(self, item, row):
        contexts = row.get("contexts", {})
        context_id = item.get("context_id")
        if context_id is not None:
            if not isinstance(context_id, str) or context_id not in contexts:
                raise ValueError("context_id must identify a listed context for this call site")
            return context_id
        if len(contexts) == 1 and len(self.units) <= 1:
            return next(iter(contexts))
        return None

    def validate(self, report, delivered):
        if not isinstance(report, dict):
            raise ValueError("discovery report must be an object")
        if "function_coverage" in report:
            coverage = report["function_coverage"]
            if not isinstance(coverage, dict):
                raise ValueError("function_coverage must be an object")
            if coverage.get("status") not in ("complete", "unverified"):
                raise ValueError("function_coverage.status must be complete or unverified")
            if "reason" in coverage and (not isinstance(coverage["reason"], str) or not coverage["reason"].strip()):
                raise ValueError("function_coverage.reason must be a nonempty string when provided")
            self.check_evidence(coverage.get("evidence"), delivered)
        sites = deepcopy(self.sites)
        proposals = self.proposals.copy()
        submitted = defaultdict(set)
        for field in ("source_candidates", "site_results"):
            if not isinstance(report.get(field, []), list):
                raise ValueError(f"{field} must be a list")
        for item in report.get("source_candidates", ()):
            key = self.report_site(item, sites, delivered)
            row = sites[key]
            if row["status"] == "no_call":
                raise ValueError("preprocessing proved that this site has no call")
            context_id = self.report_context(item, row)
            callee, kind, condition, reason, refs, connect = self.candidate(item, row, delivered)
            submitted[key, context_id].add(callee)
            if (key, callee) not in proposals and not self.known(callee, row["location"]):
                proposals[key, callee] = {**self.binding(key, callee, row["location"], kind, condition, reason, refs),
                                         "binding_evidence": connect}
            if row["status"] == "unresolved":
                row.update(status="partial", evidence=refs, reason="已确认部分目标。")
        reported = defaultdict(dict)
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
            context_id = self.report_context(item, row)
            if context_id in reported[key]:
                raise ValueError("report each site context at most once")
            reported[key][context_id] = (status, reason, refs)
            context = row.get("contexts", {}).get(context_id)
            targets = submitted[key, context_id]
            if status == "complete":
                if not targets and not any(proposal_site == key for proposal_site, _ in proposals):
                    raise ValueError("site completion requires a confirmed target")
                if context is not None and targets and not context["ambiguous"]:
                    context.update(status="complete", reason=reason, targets=sorted(set(context["targets"]) | targets))
            elif context is not None:
                context.update(status=status, reason=reason)
        for key, results in reported.items():
            row = sites[key]
            contexts = row.get("contexts", {})
            multi_context = len(self.units) > 1 or len(contexts) > 1
            completion = any(status == "complete" and (context_id is not None if multi_context
                             else submitted[key, context_id]) for context_id, (status, _, _) in results.items())
            # Without contextual metadata, a source proof can still settle a
            # genuine single-unit gap. A legacy gap with unknown scope stays open.
            if completion and not multi_context and (self.units or contexts or not self.baseline_gaps[key]):
                row.pop("unattributed_gap", None)
            pending = row.get("unattributed_gap") or any(
                ctx["ambiguous"] or ctx["status"] != "complete" for ctx in contexts.values())
            statuses = {status for status, _, _ in results.values()}
            if completion and not pending:
                status = "complete"
                row["resolved_baseline_gaps"] = self.baseline_gaps[key]
            elif row["status"] == "partial" or statuses.intersection({"partial", "complete"}):
                status = "partial"
            else:
                status = "unresolved"
            reasons = [reason for _, reason, _ in results.values()]
            if "complete" in statuses and status != "complete":
                reasons.append("部分编译上下文仍有未决目标。")
            refs = {(ref["path"], ref["start"], ref["end"]): ref for _, _, refs in results.values() for ref in refs}
            row.update(status=status, evidence=list(refs.values()), reason=" ".join(reasons))
        complete = self.coverage
        if "function_coverage" in report:
            row = report["function_coverage"]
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
        if not coverage:
            gaps.append({"caller": self.caller, "site_id": None, "kind": "analysis_gap", "location": self.source,
                         "reason": "function_coverage_unverified", "evidence": []})
        result = {"proposals": list(proposals.values()), "gaps": gaps, "sites": sites,
                "function_coverage": {"status": "complete" if coverage else "unverified",
                                     "evidence": [reference(self.body)] if coverage else []},
                "material_warnings": [{"reason": self.warning}] if self.warning else [], "telemetry": []}
        if error is not None:
            result["runtime_error"] = str(error)
        return result


def discover(task, nodes, materials, factory, guide, timeout, max_chars=None, *, on_action=None):
    session = Discovery(task, nodes, materials)
    pending, candidates, snippets = session.initial()
    if not pending and session.coverage:
        return session.result()
    ident = task["function_id"]
    node = nodes[ident]
    packet = {"task": {"kind": "discover", "function_id": ident, "task_id": task.get("task_id")},
              "function": materials.function(node), "source": session.body,
              "known_calls": [{**{key: row[key] for key in ("callee", "kind", "location")},
                               "detail": row.get("detail", {})} for row in task["outgoing"].values()],
              "open_sites": pending, "definition_candidates": candidates, "source_hints": snippets,
              "verified_no_call": {key: row for key, row in session.sites.items() if row["status"] == "no_call"},
              "configuration": materials.stage1.get("configuration"),
              "compile_arguments": materials.compilation(node),
              "index_status": session.warning or "available"}
    try:
        result, telemetry = request(factory("edge", ident), PROMPT, packet, materials, session.validate,
                                    timeout=timeout, initial_reads=[session.body, *snippets],
                                    allowed_paths=[path for path in materials.paths if path.startswith("project/")],
                                    tools={"get_compilation_context": lambda action: materials.compilation_detail(node, action)},
                                    on_action=on_action)
    except ExchangeFailure as exc:
        result = session.result(error=exc)
        telemetry = getattr(exc, "telemetry", {"error": str(exc)})
    return {**result, "telemetry": [{"role": "edge", **telemetry}]}


if __name__ == "__main__":
    json.dump(scan(sys.stdin.buffer.read()), sys.stdout, ensure_ascii=False)
