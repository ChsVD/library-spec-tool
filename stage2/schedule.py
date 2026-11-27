"""Derive the current workload and call requirements from saved results."""
from collections import defaultdict
from copy import deepcopy
import hashlib
import json

from stage1.graph import compute_scope


UNRESOLVED_DISCOVERY_KINDS = {"analysis_gap", "unresolved", "runtime_source"}


def digest(value):
    data = json.dumps(value, ensure_ascii=False, sort_keys=True).encode()
    return hashlib.sha256(data).hexdigest()


def plan(stage1, proposals, materials, discovery=None):
    graph = deepcopy(stage1["graph"])
    nodes = graph["nodes"]
    resolved_sites = {(caller, site) for caller, result in (discovery or {}).items()
                      for site, row in result.get("sites", {}).items() if row["status"] == "complete"}
    resolved_locations = {(caller, row["location"]["path"], row["location"]["line"], row["location"]["column"])
                          for caller, result in (discovery or {}).items()
                          for row in result.get("sites", {}).values() if row["status"] == "complete"}

    def resolved(record):
        loc = record["location"]
        caller = record["caller"]
        path = materials.alias(nodes[caller]["library"], loc["path"])
        return (caller, loc.get("site_id")) in resolved_sites or (
            caller, path, loc.get("line"), loc.get("column")) in resolved_locations
    if proposals:
        for ident, proposal in proposals.items():
            location = proposal["path"].removeprefix(materials.alias("target", ""))
            graph["edges"]["stage2-" + ident] = {
                "caller": proposal["caller"], "callee": proposal["callee"],
                "callsites": [{"path": location, "line": proposal["line"], "column": proposal["column"],
                               "kind": proposal["binding_kind"], "evidence": "stage2_discovery",
                               "site_id": proposal.get("site_id"), "proposal_id": ident}],
            }
        scope = compute_scope(graph, stage1["scope"]["entry_ids"])
    else:
        scope = stage1["scope"]

    selected = set(scope["function_ids"])
    reached = set(scope["reached_ids"])
    calls = {}
    outgoing, incoming = defaultdict(dict), defaultdict(dict)

    def add(caller, callee, location, kind, detail=None):
        if caller not in reached or (caller not in selected and callee not in selected):
            return
        if location.get("path") and location.get("line"):
            library = nodes[caller]["library"]
            location = {**location, "path": materials.alias(library, location["path"])}
        key = "call-" + digest([caller, callee, kind, location, detail])[:24]
        calls[key] = {"caller": caller, "callee": callee, "kind": kind, "location": location}
        if detail:
            calls[key]["detail"] = detail
        outgoing[caller][key] = calls[key]
        if callee:
            incoming[callee][key] = calls[key]

    staged_sites = {(row["caller"], row["callee"], row["site_id"]) for row in proposals.values()
                    if row.get("site_id")}
    for edge in graph["edges"].values():
        caller, callee = edge["caller"], edge["callee"]
        for site in edge["callsites"]:
            if "proposal_id" not in site and (caller, callee, site.get("site_id")) in staged_sites:
                continue
            kind = "reuse" if nodes[callee]["library"] != "target" else "internal"
            loc = {k: site.get(k) for k in ("path", "line", "column")}
            extra = {"source_kind": site["kind"], "evidence": site["evidence"]}
            if site.get("site_id"):
                extra["site_id"] = site["site_id"]
            if "proposal_id" in site:
                extra["proposal"] = proposals[site["proposal_id"]]
            add(caller, callee, loc, kind, extra)
    kept_boundaries = {(caller, row["location"]["path"], row["location"]["line"], row["location"]["column"])
                       for caller, result in (discovery or {}).items() for row in result.get("sites", {}).values()
                       if row.get("keep_external_call")}
    for record in graph["external_calls"]:
        site = (record["caller"], record["location"].get("site_id"))
        loc = record["location"]
        caller = record["caller"]
        key = (caller, materials.alias(nodes[caller]["library"], loc["path"]), loc.get("line"), loc.get("column"))
        if resolved(record) and key not in kept_boundaries:
            continue
        add(record["caller"], None, record["location"], "external", record)
    for record in graph["analysis_gaps"]:
        site = (record["caller"], record["location"].get("site_id"))
        if resolved(record):
            continue
        add(record["caller"], None, record["location"], "unresolved", record)
    # A reference-mediated callback may be known only as a scheduling dependency.
    # Keep its relation separate from real call sites.
    dependencies = defaultdict(set)
    for edge in scope.get("callback_dependencies", []):
        dependencies[edge["callee"]].add(edge["caller"])
    return scope, nodes, calls, outgoing, incoming, dependencies


def task_description(members, nodes, outgoing, incoming, dependencies, valid, *, peers=()):
    outgoing_calls = {key: row for ident in members for key, row in outgoing[ident].items()}
    incoming_calls = {key: row for ident in members for key, row in incoming[ident].items()}
    parents = {row["caller"] for row in incoming_calls.values()} | set().union(
        *(dependencies[ident] for ident in members))
    upstream = {}
    for parent in sorted(parents - set(members) - set(peers)):
        result = valid.get(parent)
        status = result and result.get("generation_status", result["status"])
        usable = status in ("approved", "conditional")
        upstream[parent] = None
        if usable:
            draft = result["draft"]
            upstream[parent] = {k: draft[k] for k in ("cases", "assumptions")}
            upstream[parent]["status"] = status
            if result.get("body_review") is not None:
                upstream[parent]["body_review"] = result["body_review"]
            upstream[parent]["call_requirements"] = [
                requirement for requirement in draft["call_requirements"] if requirement["call_id"] in incoming_calls
            ]
    return {"members": sorted(members), "functions": {ident: nodes[ident] for ident in members},
            "outgoing": outgoing_calls, "incoming": incoming_calls, "upstream": upstream}
