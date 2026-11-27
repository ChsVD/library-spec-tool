"""Independent first-visit edge role and its scoped batch tracing tool."""
from collections import defaultdict
from copy import deepcopy
import hashlib
import json
import re

from .edge_trace import TraceIndex, unique
from .exchange import exchange
from .call_syntax import configured_expansions, file_syntax


PROMPT = """You are the independent first-visit call binding analyst. Compare the function's
real Clang call sites with the stage-one bindings and examine unresolved callback flow.
You may use {"tool":"trace_targets","sites":["site-id"],"cursor":null} to trace a batch.
Use an empty sites array to request every site of this function. Repeat with next_cursor
to inspect further source paths. Use the next_action in stage1_outgoing or compilation_context
for omitted stage-one calls or compiler arguments. To query one recorded translation unit,
use {"tool":"get_compilation_context","units":["translation-unit-path"]}.
You can also submit source_candidates without an index. Each candidate contains
location {path,line,column}, callee (existing function ID), binding_kind (direct or
indirect_bound), condition, reason, evidence (delivered {path,start,end} references),
and binding_evidence (a nonempty subset of evidence establishing actual binding).
Use source reads/search and get_compilation_context to establish current configuration,
declaration identity and assignment/argument flow. Same name or type alone is insufficient.
The current function source and outgoing calls are the starting point; query old gaps only
when useful with get_unresolved_calls. No legacy list must be consumed.
The report may additionally contain source_candidates, site_results and function_coverage.
Each site_result contains location, status (complete/partial/unresolved), reason and evidence.
Complete means all possible targets have been accounted for, not merely one target found.
function_coverage contains status (complete/unverified), reason and evidence. Complete means
all calls in the full function under the current configuration have been enumerated.
Always provide these coverage fields. An empty binding list does not establish coverage.
For a trace that exceeds the delivery budget, read the listed source_to_read ranges in
full and query the site again if there is room for its chain.
A path condition describes when the recorded source supplies this value. Identical
signatures alone provide no binding. Keep runtime inputs and unavailable translation
units open. Reuse boundaries and compiler builtins require no target-function task.
Use call_syntax in the first packet: rows are syntax, not proof of active configuration or binding.
The preprocessing field is Clang output under the recorded configuration. An empty_statement is already accounted for: it executes no call. Use this evidence without re-searching config headers. An expanded_line is the whole source line, not necessarily just this expression.
Use its short site key (e.g. "c1") or its full location in report.location. For citations in
this source file you may use "body" (full caller) or "L129" (delivered line 129) in any
evidence list. Existing targets, definition candidates and local evidence are listed per row.
Use get_call_syntax with sites (e.g. ["c1","c3"]) or its next_action to inspect more rows.
For indexed sites use their index_sites with trace_targets. Do not query if the packet suffices.
Submit once via finish. Example for a fully inspected body with no missing calls:
{"tool":"finish","report":{"bindings":[],"notes":[],"source_candidates":[],"site_results":[],
"function_coverage":{"status":"complete","reason":"all active calls accounted for","evidence":[
{"path":"<delivered caller path>","start":1,"end":3}]}}}
If a callback setter accepts an external value and its possible targets cannot be bounded, cite the
setter and mark the call partial or unresolved. Once remaining uncertainty has that concrete source,
submit the supported result; discovering every possible caller is not required.
For missing calls populate source_candidates and site_results as specified above, or select delivered
proposable trace IDs in bindings. Runtime inputs and uncertain target sets stay open.
"""


def size(value):
    return len(json.dumps(value, ensure_ascii=False))


def extract_locations(row):
    for step in row["chain"]:
        yield step["kind"], "location", step.get("location")
        for field in ("parameter_location", "spelling"):
            if field in step:
                yield step["kind"], field, step[field]
    for item in row["conditions"]:
        yield "condition", "location", item.get("location")


class TraceSession:
    def __init__(self, index, reader, caller, outgoing):
        self.index = index
        self.reader = reader
        self.caller = caller
        self.sites = index.sites(caller)
        self.empty_macros = {}
        self.outgoing = outgoing
        self.confirmed_sites, self.confirmed_locations = set(), set()
        for found in self.outgoing.values():
            detail = found.get("detail", {})
            if detail.get("source_kind") not in ("direct", "indirect_bound"):
                continue
            loc = found["location"]
            found_site = loc.get("site_id") or detail.get("site_id")
            if found_site:
                self.confirmed_sites.add((found["callee"], found_site))
            else:
                self.confirmed_locations.add((found["callee"], loc.get("path"), loc.get("line"),
                                              loc.get("column")))
        self.delivered = {}
        self._traces = {}

    def present_sites(self):
        sites = []
        for ident, entries in self.sites.items():
            call = entries[0]
            sites.append({"site_id": ident, "location": call["location"],
                          "expression": call.get("expression"),
                          "statuses": sorted({trace["kind"] for trace in self.traces(ident)}),
                          "translation_units": sorted({row["unit"] for row in entries})})
        return sites

    def known(self, trace):
        target = trace.get("target_id")
        loc = trace["location"]
        return (target, trace["site_id"]) in self.confirmed_sites or (
            loc and (target, loc["path"], loc["line"], loc["column"]) in self.confirmed_locations)

    def stage1_calls(self, cursor, budget):
        outgoing = [(key, row) for key, row in self.outgoing.items() if row["kind"] != "unresolved"]
        if cursor is not None and (type(cursor) is not int or not 0 <= cursor < len(outgoing)):
            raise ValueError("invalid stage-one call cursor")
        result = {"calls": {}, "call_count": len(outgoing), "next_action": None}
        for offset in range(cursor or 0, len(outgoing)):
            ident, row = outgoing[offset]
            result["calls"][ident] = row
            if size(result) + 100 > budget:
                del result["calls"][ident]
                result["next_action"] = {"tool": "get_stage1_calls", "cursor": offset}
                break
        return result

    def traces(self, site):
        if site not in self._traces:
            rows = unique(row for call in self.sites[site] for row in self.index.trace(call))
            self._traces[site] = [
                {**row, "proposable": bool(row.get("target_id")) and not self.known(row)}
                for row in rows
            ]
        return self._traces[site]

    def source_evidence(self, row):
        pending, refs, unavailable = [], [], []
        seen = {}
        for kind, field, loc in extract_locations(row):
            path, line = (loc.get("path"), loc.get("line")) if loc else (None, None)
            if not isinstance(path, str) or type(line) is not int:
                unavailable.append({"kind": kind, "field": field, "location": loc})
                continue
            ref = {"path": path, "start": line, "end": line}
            key = path, line
            if key not in seen:
                try:
                    self.reader.check_citation(ref)
                except ValueError:
                    already_delivered = False
                else:
                    already_delivered = True
                try:
                    excerpt = self.reader.excerpt(**ref)
                except (OSError, ValueError):
                    seen[key] = False
                else:
                    seen[key] = True
                    refs.append(ref)
                    if not already_delivered:
                        pending.append(excerpt)
            if not seen[key]:
                unavailable.append({"kind": kind, "field": field, "location": loc})
        return pending, refs, unavailable

    def trace_targets(self, sites, cursor=None, *, budget=10000, initial=False):
        if (not isinstance(sites, list) or any(not isinstance(i, str) or i not in self.sites for i in sites)
                or len(set(sites)) != len(sites)):
            raise ValueError("sites must contain unique call site IDs of the current function")
        selected = tuple(sites) or tuple(self.sites)
        key = hashlib.sha256(json.dumps(selected).encode()).hexdigest()[:16]
        site_index, offset = 0, 0
        if cursor is not None:
            if (not isinstance(cursor, list) or len(cursor) != 3 or cursor[0] != key
                    or any(type(n) is not int or n < 0 for n in cursor[1:])):
                raise ValueError("invalid trace cursor for the requested sites")
            site_index, offset = cursor[1:]
            if site_index >= len(selected) or offset >= len(self.traces(selected[site_index])):
                raise ValueError("trace cursor is outside the available source paths")
        position = ((index, i) for index in range(site_index, len(selected))
                    for i in range(offset if index == site_index else 0, len(self.traces(selected[index]))))
        result = {"results": [], "source": [], "next_cursor": None, "truncated": False,
                  "status": "indexed" if selected else self.index.index_gap or "no_indexed_calls"}
        for index, row_index in position:
            row = self.traces(selected[index])[row_index]
            checkpoint = deepcopy(self.reader.reads)
            pending, refs, unavailable = self.source_evidence(row)
            record = {**row, "evidence": refs}
            if unavailable:
                record.update(kind="analysis_gap", reason="trace_source_unavailable", proposable=False,
                              missing_evidence=unavailable)
            if size(result) + size(record) + size(pending) + 120 > budget:
                self.reader.reads = checkpoint
                compact = {k: row[k] for k in ("trace_id", "site_id", "location", "translation_unit", "target_id")
                           if k in row}
                compact.update(kind="analysis_gap", reason=record["reason"] if unavailable
                               else "trace_record_exceeds_budget", proposable=False, evidence=[], chain=[],
                               conditions=[])
                if initial or result["results"] or size(result) + size(compact) + 120 > budget:
                    result.update(next_cursor=[key, index, row_index], truncated=True)
                    break
                details = ({"missing_evidence": unavailable} if unavailable else
                           {"source_to_read": [{k: excerpt[k] for k in ("path", "start", "end")}
                                               for excerpt in pending]})
                if size(result) + size(compact) + size(details) + 120 <= budget:
                    compact.update(details)
                result["results"].append(compact)
                if unavailable:
                    self.delivered[row["trace_id"]] = compact
                else:
                    self.delivered.setdefault(row["trace_id"], compact)
                continue
            result["results"].append(record)
            result["source"].extend(pending)
            self.delivered[row["trace_id"]] = record
        return result

    def coverage(self):
        node = self.index.nodes[self.caller]
        failed = self.index.failed
        own = [row for row in failed if row["path"] == self.index.location_for(self.caller)["path"]]
        result = []
        if node["status"] == "syntax_fallback":
            result.append({"kind": "analysis_gap", "reason": "translation_unit_unavailable",
                           "location": self.index.location_for(self.caller)})
        if failed and (own or any(not row.get("callee") for entries in self.sites.values() for row in entries)):
            result.append({"kind": "analysis_gap", "reason": "translation_units_unavailable",
                           "affected_units": failed})
        return [{**row, "caller": self.caller, "site_id": None,
                 "configuration": self.index.config, "evidence": []} for row in result]

    def validate(self, report):
        if not isinstance(report, dict) or not {"bindings", "notes"} <= set(report) or set(report) - {"bindings", "notes", "source_candidates", "site_results", "function_coverage"}:
            raise ValueError("edge report requires bindings and notes")
        values = report["bindings"]
        if (not isinstance(values, list) or any(not isinstance(i, str) or i not in self.delivered
                                                 or not self.delivered[i]["proposable"] for i in values)
                or len(set(values)) != len(values)):
            raise ValueError("bindings must name distinct, delivered, source-supported traces")
        notes = report["notes"]
        if not isinstance(notes, list):
            raise ValueError("notes must be a list")
        parsed_notes = {}
        for note in notes:
            if (not isinstance(note, dict) or set(note) != {"trace_id", "reason"}
                    or not isinstance(note["trace_id"], str) or note["trace_id"] in values
                    or note["trace_id"] not in self.delivered or note["trace_id"] in parsed_notes
                    or not isinstance(note["reason"], str) or not note["reason"].strip()
                    or len(note["reason"]) > 1000):
                raise ValueError("notes require a delivered unresolved trace and a nonempty reason")
            trace = self.delivered[note["trace_id"]]
            if not trace["proposable"] and trace["kind"] in ("bound", "compiler_builtin", "reuse_boundary"):
                raise ValueError("notes must refer to an unresolved or declined binding")
            parsed_notes[note["trace_id"]] = note["reason"]
        selected = defaultdict(list)
        gaps = self.coverage()
        for ident in values:
            trace = self.delivered[ident]
            for ref in trace["evidence"]:
                self.reader.check_citation(ref)
            selected[trace["site_id"], trace["target_id"]].append(trace)
        for site in self.sites:
            rows = self.traces(site)
            for trace in rows:
                ident = trace["trace_id"]
                delivered = self.delivered.get(ident)
                if ident in values or trace["kind"] == "bound" and not trace["proposable"]:
                    continue
                if trace["kind"] == "reuse_boundary" and trace.get("target_id") and not trace["proposable"]:
                    continue
                payload = delivered or {**trace, "evidence": []}
                if trace["proposable"] and (not delivered or delivered["proposable"]):
                    payload = {**payload, "kind": "analysis_gap", "reason": "binding_not_confirmed"
                               if delivered else "binding_trace_not_delivered"}
                if ident in parsed_notes:
                    payload = {**payload, "note": parsed_notes[ident]}
                gaps.append({**payload, "caller": self.caller})
        proposals = []
        for (site, target), traces in selected.items():
            exemplar = traces[0]
            paths = [(row["conditions"], row["chain"]) for row in traces]
            guards = [" && ".join(
                cond["expression"] if cond["value"] else "!(" + cond["expression"] + ")" for cond in conditions
            ) or "true" for conditions, _ in paths]
            loc = exemplar["location"]
            proposals.append({"caller": self.caller, "callee": target, "site_id": site,
                              "path": loc["path"], "line": loc["line"], "column": loc["column"],
                              "binding_kind": exemplar["binding_kind"],
                              "condition": " || ".join(dict.fromkeys(guards)),
                              "reason": "Clang declaration identity and indexed value flow",
                              "evidence": unique(ref for row in traces for ref in row["evidence"]),
                              "traces": [{"trace_id": row["trace_id"], "conditions": row["conditions"],
                                          "chain": row["chain"], "translation_unit": row["translation_unit"]}
                                         for row in traces]})
        return self.validate_source_report(report, proposals, gaps)

    def checked_refs(self, refs):
        if not isinstance(refs, list) or not refs:
            raise ValueError("source evidence must be nonempty")
        for ref in refs:
            self.reader.check_citation(ref)
            self.reader.lines(ref["path"])  # recheck the current snapshot digest
        return refs

    def site_location(self, location):
        if not isinstance(location, dict) or set(location) != {"path", "line", "column"}:
            raise ValueError("location requires path, line and column")
        own = self.index.nodes[self.caller]["source"]
        path = self.index.location_for(self.caller)["path"]
        line, column = location["line"], location["column"]
        if (location["path"] != path or type(line) is not int or type(column) is not int
                or not own["line"] <= line <= own.get("end_line", own["line"]) or column < 1):
            raise ValueError("call location is outside the current function")
        lines, _ = self.reader.lines(path)
        if column > len(lines[line - 1]):
            raise ValueError("call column is outside source line")
        self.reader.check_citation({"path": path, "start": line, "end": line})
        matches = {site for site, rows in self.sites.items()
                   if any(all(row["location"].get(k) == v for k, v in location.items()) for row in rows)}
        for row in self.outgoing.values():
            loc = row["location"]
            if all(loc.get(k) == v for k, v in location.items()):
                site = loc.get("site_id") or row.get("detail", {}).get("site_id")
                if site:
                    matches.add(site)
        if len(matches) > 1:
            raise ValueError("ambiguous call location; expanded calls need distinct identities")
        return next(iter(matches)) if matches else "source-" + hashlib.sha256(
            json.dumps([self.index.config, self.caller, location], sort_keys=True).encode()).hexdigest()[:24]

    def validate_source_report(self, report, proposals, gaps):
        for field in ("source_candidates", "site_results"):
            if not isinstance(report.get(field, []), list):
                raise ValueError(field + " must be a list")
        for row in report.get("source_candidates", []):
            required = {"location", "callee", "binding_kind", "condition", "reason", "evidence", "binding_evidence"}
            if not isinstance(row, dict) or set(row) != required or any(
                    not isinstance(row[k], str) for k in ("callee", "binding_kind", "condition", "reason")):
                raise ValueError("invalid source candidate fields")
            site = self.site_location(row["location"])
            if (row["location"]["line"], row["location"]["column"]) in self.empty_macros:
                raise ValueError("this expression expands to an empty statement")
            target = self.index.nodes.get(row["callee"])
            if not target or target["status"] not in ("definition", "reference_declaration"):
                raise ValueError("candidate requires an identified target")
            if row["binding_kind"] not in ("direct", "indirect_bound"):
                raise ValueError("invalid binding kind")
            if not row.get("reason", "").strip() or not row.get("condition", "").strip():
                raise ValueError("candidate requires binding reason and condition")
            if row["binding_kind"] == "direct":
                lines, _ = self.reader.lines(row["location"]["path"])
                expr = lines[row["location"]["line"] - 1][row["location"]["column"] - 1:]
                if not re.match(re.escape(target["symbol"]) + r"\s*\(", expr):
                    raise ValueError("direct candidate does not match the call expression")
                caller_node = self.index.nodes[self.caller]
                if target.get("linkage") == "internal" and not (
                        target["source"]["path"] == caller_node["source"]["path"] or
                        any(unit in caller_node.get("translation_units", []) for unit in target.get("translation_units", []))):
                    raise ValueError("internal target is outside the caller translation units")
            refs = self.checked_refs(row["evidence"])
            binding_refs = self.checked_refs(row["binding_evidence"])
            if any(ref not in refs for ref in binding_refs):
                raise ValueError("binding evidence must be part of evidence")
            target_loc = self.index.location_for(row["callee"])
            if not any(ref["path"] == target_loc["path"] and ref["start"] <= target_loc["line"] <= ref["end"] for ref in refs):
                raise ValueError("target declaration or definition must be delivered")
            # A target definition alone cannot establish an argument/assignment binding.
            if not any(ref["path"] != target_loc["path"] or ref["start"] < target_loc["line"]
                       or ref["end"] > target["source"].get("end_line", target_loc["line"]) for ref in binding_refs):
                raise ValueError("target definition alone is insufficient binding evidence")
            loc = row["location"]
            trace = {"target_id": row["callee"], "site_id": site, "location": loc}
            if not self.known(trace):
                proposals.append({"caller": self.caller, "callee": row["callee"], "site_id": site,
                                  **loc, "binding_kind": row["binding_kind"], "condition": row["condition"],
                                  "reason": row["reason"], "evidence": refs})
        results = {}
        for row in report.get("site_results", []):
            if not isinstance(row, dict) or set(row) != {"location", "status", "reason", "evidence"} or not isinstance(row["reason"], str):
                raise ValueError("invalid site result fields")
            site = self.site_location(row["location"])
            if site in results or row["status"] not in ("complete", "partial", "unresolved") or not row.get("reason", "").strip():
                raise ValueError("invalid or duplicate call completion report")
            self.checked_refs(row["evidence"])
            existing_boundary = any(call["kind"] == "external"
                                    and all(call["location"].get(k) == v for k, v in row["location"].items())
                                    and (call["detail"].get("declaration") or
                                         call["detail"].get("kind") == "compiler_builtin")
                                    for call in self.outgoing.values())
            if existing_boundary and row["status"] == "complete" and not any(p["site_id"] == site for p in proposals):
                row = {**row, "keep_external_call": True}
            no_call = (row["location"]["line"], row["location"]["column"]) in self.empty_macros
            if row["status"] == "complete" and not (no_call or existing_boundary or any(p["site_id"] == site for p in proposals)
                    or any(s == site for _, s in self.confirmed_sites)
                    or any((target, row["location"]["path"], row["location"]["line"], row["location"]["column"])
                           in self.confirmed_locations for target in self.index.nodes)
                    or any(t["kind"] in ("compiler_builtin", "reuse_boundary") for t in
                           (self.traces(site) if site in self.sites else []))):
                row = {**row, "status": "unresolved",
                       "reason": "No confirmed target or indexed boundary at this location. " + row["reason"]}
            if row["status"] == "complete" and site in self.sites:
                identified = {p["callee"] for p in proposals if p["site_id"] == site}
                if any(trace.get("target_id") and trace["target_id"] not in identified and not self.known(trace)
                       for trace in self.traces(site)):
                    raise ValueError("complete would discard a remaining indexed target")
            results[site] = row
        for (line, col), info in self.empty_macros.items():
            location = {"path": info["unit"], "line": line, "column": col}
            try:
                site = self.site_location(location)
            except ValueError:
                continue
            results[site] = {"location": location, "status": "complete",
                             "reason": "Clang expanded this statement to a semicolon in the recorded unit",
                             "preprocessing": info, "evidence": [{"path": info["unit"], "start": line, "end": line}]}
        for proposal in proposals:
            if proposal["site_id"] not in results:
                gaps.append({"caller": self.caller, "site_id": proposal["site_id"], "kind": "unresolved",
                             "reason": "target_set_completeness_unverified",
                             "location": {k: proposal[k] for k in ("path", "line", "column")}})
        for site, row in results.items():
            if row["status"] == "complete":
                if any(g.get("site_id") == site and g["kind"] == "runtime_source" for g in gaps):
                    raise ValueError("runtime callback source remains open")
                gaps = [g for g in gaps if g.get("site_id") != site]
            else:
                gaps.append({"caller": self.caller, "site_id": site, "kind": "unresolved",
                             "reason": row["reason"], "location": row["location"], "evidence": row["evidence"]})
        coverage = report.get("function_coverage", {"status": "unverified", "reason": "call enumeration not confirmed", "evidence": []})
        if not isinstance(coverage, dict) or set(coverage) != {"status", "reason", "evidence"} or not isinstance(coverage["reason"], str):
            raise ValueError("invalid function coverage fields")
        if coverage["status"] not in ("complete", "unverified") or not coverage.get("reason", "").strip():
            raise ValueError("invalid function coverage")
        if coverage["status"] == "complete":
            self.checked_refs(coverage["evidence"])
            own = self.index.nodes[self.caller]["source"]
            self.reader.check_citation({"path": self.index.location_for(self.caller)["path"],
                                       "start": own["line"], "end": own.get("end_line", own["line"])})
        else:
            gaps.append({"caller": self.caller, "site_id": None, "kind": "analysis_gap",
                         "reason": "function_coverage_unverified", "note": coverage["reason"]})
        warnings = ([{"reason": self.index.index_gap}] if self.index.index_gap else [])
        return {"proposals": unique(proposals), "gaps": unique(gaps), "sites": results,
                "function_coverage": coverage, "material_warnings": warnings}


def uncovered_ranges(first, last, covered):
    """Subtract source already in the function body or this syntax page."""
    for begin, end in sorted(covered):
        if end < first:
            continue
        if begin > last:
            break
        if first < begin:
            yield first, begin - 1
        first = max(first, end + 1)
        if first > last:
            return
    yield first, last


def discover(task, nodes, materials, factory, guide, timeout, max_chars):
    """Run the isolated edge role and return a report for atomic scheduler commit."""
    from .packets import build_packet

    caller, = task["members"]
    if not hasattr(materials, "edge_trace_index"):
        materials.edge_trace_index = TraceIndex(materials, materials.stage1)
    index = materials.edge_trace_index
    reader = materials.reader()
    reader.edge_search = True
    session = TraceSession(index, reader, caller, task["outgoing"])
    reader.contract_actions = {
        "get_unresolved_calls": lambda action: {"calls": {
            key: row for key, row in session.outgoing.items() if row["kind"] == "unresolved"}},
        "get_stage1_calls": lambda action: session.stage1_calls(
            action.get("cursor"), min(10000, reader.delivery_budget)),
    }
    source = index.location_for(caller)
    syntax = file_syntax(materials, source["path"])
    local_calls = [call for call in syntax.get("calls", []) if source["line"] <= call[0] <= source["end_line"]
                   and syntax.get("owners", {}).get(f"{call[0]}:{call[1]}", nodes[caller]["name"]) == nodes[caller]["name"]]
    expansions, preprocessing_status = configured_expansions(materials, source["path"], syntax.get("calls", []))
    for line, col, _, _ in local_calls:
        proof = expansions.get((line, col))
        loc = {"path": source["path"], "line": line, "column": col}
        indexed_or_bound = any(all(row["location"].get(k) == v for k, v in loc.items())
                               for rows in session.sites.values() for row in rows) or any(
            row["kind"] != "unresolved" and all(row["location"].get(k) == v for k, v in loc.items())
            for row in session.outgoing.values())
        if proof and proof.get("empty_statement") and not indexed_or_bound:
            session.empty_macros[line, col] = proof
    catalog = {f"c{i}": call for i, call in enumerate(local_calls, 1)}

    def syntax_page(action, budget):
        chosen = action.get("sites", list(catalog))
        cursor = action.get("cursor", 0)
        hint_offset = action.get("hint_offset", 0)
        if type(hint_offset) is not int or hint_offset < 0:
            raise ValueError("invalid syntax evidence offset")
        if (not isinstance(chosen, list) or any(not isinstance(k, str) or k not in catalog for k in chosen)
                or type(cursor) is not int or not 0 <= cursor <= len(chosen)):
            raise ValueError("invalid call syntax query")
        page = {"rows": [], "source": [], "count": len(chosen), "next_action": None,
                "parse_issues": syntax.get("unavailable") or [span for span in syntax.get("errors", [])
                    if span[0] <= source["end_line"] and span[1] >= source["line"]]}
        path = source["path"]
        lines, _ = reader.lines(path)
        for offset in range(cursor, len(chosen)):
            key = chosen[offset]
            line, col, expr, kind = catalog[key]
            loc = {"path": path, "line": line, "column": col}
            indexed = [i for i, entries in session.sites.items() if any(
                all(entry["location"].get(k) == v for k, v in loc.items()) for entry in entries)]
            existing = sorted({r["callee"] for r in session.outgoing.values() if r.get("callee") and
                               r.get("detail", {}).get("source_kind") in ("direct", "indirect_bound") and
                               all(r["location"].get(k) == v for k, v in loc.items())})
            refs = {}
            targets = []
            for ident in local_definitions.get(expr, []):
                at = nodes[ident]["source"]["line"]
                targets.append({"id": ident, "line": at})
                refs[at] = "definition"
            token = re.search(r"[A-Za-z_]\w*$", expr)
            hints = syntax.get("hints", {}).get(token.group(), []) if token else []
            for at, label in hints[hint_offset:hint_offset + 12]:
                refs.setdefault(at, label)
            row = {"site": key, "location": loc, "expression": expr, "syntax": kind,
                   "existing_targets": existing, "definition_candidates": targets, "index_sites": indexed,
                   "local_hints": [[at, label] for at, label in refs.items()], "hint_count": len(hints)}
            if (line, col) in expansions:
                row["preprocessing"] = expansions[line, col]
            if len(hints) > hint_offset + 12:
                row["more_hints"] = {"tool": "get_call_syntax", "sites": [key], "hint_offset": hint_offset + 12}
            covered = [(source["line"], source["end_line"])]
            covered.extend((ref["start"], ref["end"]) for ref in page["source"])
            proof = expansions.get((line, col))
            spans = syntax.get("bindings", {}).get(token.group(), {}) if token and not existing and not proof else {}
            excerpts = []
            for at, label in refs.items():
                # The configured expansion already identifies the active macro definition.
                if (proof and proof.get("definition") and label.startswith("preproc_")
                        and proof["definition"] != {"path": path, "line": at}):
                    continue
                for first, last in spans.get(str(at), [(at, at)]):
                    for begin, end in uncovered_ranges(first, last, covered):
                        excerpt = "\n".join(lines[begin-1:end])
                        if len(excerpt) > 2400:
                            row["read_hints_by_line"] = True
                            continue
                        excerpts.append({"path": path, "start": begin, "end": end, "text": excerpt})
                        covered.append((begin, end))
            if size(page) + size(row) + size(excerpts) + 300 > budget:
                if page["rows"]:
                    page["next_action"] = {"tool": "get_call_syntax", "cursor": offset}
                    if hint_offset:
                        page["next_action"]["hint_offset"] = hint_offset
                    if "sites" in action:
                        page["next_action"]["sites"] = chosen
                    break
                excerpts = []
                row["read_hints_by_line"] = True
            page["rows"].append(row)
            page["source"].extend(excerpts)
        for ref in page["source"]:
            reader.record_read(path, ref["start"], ref["end"], materials.digests[path])
        return page

    local_definitions = defaultdict(list)
    for ident, node in nodes.items():
        if (node["library"] == nodes[caller]["library"] and node["source"]["path"] == nodes[caller]["source"]["path"]
                and node["status"] == "definition"):
            local_definitions[node["name"]].append(ident)
    reader.contract_actions["get_call_syntax"] = lambda action: syntax_page(action, min(10000, reader.delivery_budget))
    def trace_or_syntax(action):
        sites = action["sites"]
        budget = min(10000, reader.delivery_budget)
        if isinstance(sites, list) and sites and all(isinstance(k, str) and k in catalog for k in sites):
            return syntax_page(action, budget)
        return session.trace_targets(sites, action.get("cursor"), budget=budget)

    reader.contract_actions["trace_targets"] = trace_or_syntax
    catalog_page = syntax_page({}, min(6500, max_chars // 8))
    initial_calls = session.stage1_calls(None, min(5800, max_chars // 10))
    task = {**task, "outgoing": initial_calls.pop("calls")}
    issues = session.coverage()
    for issue in issues:
        if len(issue.get("affected_units", [])) > 10:
            issue["affected_unit_count"] = len(issue["affected_units"])
            issue["affected_units"] = issue["affected_units"][:10]
    extra = {"function_id": caller, "call_syntax": catalog_page, "preprocessing_status": preprocessing_status, "site_count": len(session.sites),
             "index_coverage": {"issues": issues,
                                "status": "unavailable" if index.index_gap else
                                "indexed" if session.sites else "no_indexed_calls"}}
    # Deliver short indexed evidence for unresolved expressions already visible in the packet.
    inspect = list(dict.fromkeys(i for row in catalog_page["rows"] if not row["existing_targets"]
                                 for i in row["index_sites"] if any(t["proposable"] for t in session.traces(i))))
    if inspect:
        extra["initial_trace"] = session.trace_targets(inspect[:8], budget=min(3800, max_chars // 12), initial=True)
    if initial_calls["next_action"]:
        extra["stage1_outgoing"] = initial_calls
    data = build_packet(task, max_chars, materials=materials, reader=reader, nodes=nodes, extra=extra,
                        prompt=PROMPT, role="edge")
    def validate_report(report, _):
        if isinstance(report, dict):
            report = deepcopy(report)
            entries = []
            for field in ("source_candidates", "site_results"):
                if isinstance(report.get(field), list):
                    entries.extend(report[field])
            entries.append(report.get("function_coverage"))
            for entry in entries:
                if not isinstance(entry, dict):
                    continue
                site = entry.get("location")
                if isinstance(site, str) and site in catalog:
                    line, col, _, _ = catalog[site]
                    entry["location"] = {"path": source["path"], "line": line, "column": col}
                for field in ("evidence", "binding_evidence"):
                    if not isinstance(entry.get(field), list):
                        continue
                    for pos, ref in enumerate(entry[field]):
                        if ref == "body":
                            first, last = source["line"], source["end_line"]
                        elif isinstance(ref, str) and re.fullmatch(r"L[0-9]{1,9}", ref):
                            first = last = int(ref[1:])
                        else:
                            continue
                        entry[field][pos] = {"path": source["path"], "start": first, "end": last}
        return session.validate(report)

    try:
        result = exchange(factory("edge", caller), PROMPT, {"guide": "", "data": data}, reader,
                          validate_report, timeout=timeout, max_chars=max_chars,
                          edge_timing=True)
    except ValueError as exc:
        result = {"error": str(exc)}
    result["telemetry"] = [{"role": "edge", **reader.exchange_stats}]
    return result
