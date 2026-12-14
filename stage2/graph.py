"""Read the stage-one graph, adding only the accepted discovery overlays."""
from collections import defaultdict, deque

from stage1.graph import compute_scope

from .inputs import digest


class WorkGraph:
    def __init__(self, stage1, materials, discovery):
        baseline = stage1["graph"]
        self.nodes = baseline["nodes"]
        self.calls, self.outgoing, self.incoming = {}, defaultdict(dict), defaultdict(dict)
        sites = {}
        sites_by_position = defaultdict(list)
        self.accepted_edges, self.material_warnings = {}, []
        edges = dict(baseline["edges"])
        for caller, result in discovery.items():
            for warning in result.get("material_warnings", []):
                if warning not in self.material_warnings:
                    self.material_warnings.append(warning)
            for site_id, row in result.get("sites", {}).items():
                loc = row.get("location") or {}
                sites[caller, site_id] = row
                if loc:
                    sites_by_position[caller, loc["path"], loc.get("line"), loc.get("column")].append(row)
            for proposal in result.get("proposals", []):
                ident = digest([caller, proposal["callee"], proposal["site_id"]])[:24]
                self.accepted_edges[ident] = proposal
                edges["discovery-" + ident] = {
                    "caller": caller, "callee": proposal["callee"], "callsites": [proposal],
                }
        # compute_scope annotates its node dictionary, so keep the supplied baseline immutable.
        graph = {**baseline, "nodes": {key: dict(row) for key, row in self.nodes.items()}, "edges": edges}
        self.scope = compute_scope(graph, stage1["scope"]["entry_ids"]) if discovery else stage1["scope"]
        self.selected = set(self.scope["function_ids"])
        reached = set(self.scope["reached_ids"])
        self.coverage_gaps = []

        def add(caller, callee, kind, loc, detail):
            if caller not in reached or (caller not in self.selected and callee not in self.selected):
                return
            loc = {k: loc.get(k) for k in ("path", "line", "column")}
            if loc["path"]:
                loc["path"] = materials.alias(self.nodes[caller]["library"], loc["path"])
            ident = "call-" + digest([caller, callee, kind, loc, detail.get("site_id")])[:24]
            row = {"caller": caller, "callee": callee, "kind": kind, "location": loc, "detail": detail}
            self.calls[ident] = row
            self.outgoing[caller][ident] = row
            if callee:
                self.incoming[callee][ident] = row

        for edge in edges.values():
            caller, callee = edge["caller"], edge["callee"]
            kind = "internal" if self.nodes[callee]["library"] == "target" else "reuse"
            for site in edge["callsites"]:
                add(caller, callee, kind, site, {**site, "source_kind": site.get("binding_kind", site.get("kind"))})
        for key, kind in (("external_calls", "external"), ("analysis_gaps", "unresolved")):
            for record in baseline[key]:
                caller, loc = record["caller"], record["location"]
                path = materials.alias(self.nodes[caller]["library"], loc["path"])
                site_id = loc.get("site_id")
                matches = sites_by_position[caller, path, loc.get("line"), loc.get("column")]
                site = sites.get((caller, site_id), {}) if site_id else (matches[0] if len(matches) == 1 else {})
                if site.get("status") == "no_call" and len(self.nodes[caller].get("translation_units", ())) <= 1:
                    continue
                if site.get("status") == "complete" and (
                        (kind == "unresolved" and digest(record) in site.get("resolved_baseline_gaps", ()))
                        or (kind == "external" and record.get("kind") != "compiler_builtin"
                            and not site.get("keep_external_call"))):
                    continue
                add(caller, None, kind, loc, {**record, "site_id": loc.get("site_id")})
                if kind == "unresolved" and caller in reached:
                    self.coverage_gaps.append(record)
        for caller, result in discovery.items():
            for row in result.get("gaps", []):
                self.coverage_gaps.append({**row, "caller": caller,
                                           "gap_id": "gap-" + digest([caller, row])[:24]})

        callbacks = defaultdict(set)
        for edge in self.scope.get("callback_dependencies", []):
            callbacks[edge["callee"]].add(edge["caller"])
        self.groups = {}
        self.parents = defaultdict(set)
        for group in self.scope["components"]:
            ident, members = group["id"], group["functions"]
            self.groups[ident] = self.order(members, callbacks)
        for parent, child in self.scope["component_edges"]:
            self.parents[child].add(parent)

    @classmethod
    def from_records(cls, stage1, paths, records):
        discovery = {ident: row["discovery"] for ident, row in records.items() if "discovery" in row}
        return cls(stage1, paths, discovery)

    def fields(self):
        return {"scope": self.scope, "calls": self.calls, "analysis_gaps": self.coverage_gaps,
                "accepted_edges": self.accepted_edges}

    def check_frozen(self, run):
        if run["phase"] != "discovery" and run["graph_sha256"] != digest([self.scope, self.calls]):
            raise ValueError("frozen work graph differs from the checkpoint")

    def order(self, members, callbacks):
        component = set(members)

        def rank(ident):
            loc = self.nodes[ident]["source"]
            return loc["path"], loc["line"], self.nodes[ident]["name"], ident

        roots = [key for key in members if callbacks[key] - component or any(
            row["caller"] not in component for row in self.incoming[key].values())]
        result, seen = [], set()
        for seed in [*sorted(roots, key=rank), *sorted(members, key=rank)]:
            remaining = deque([seed])
            while remaining:
                key = remaining.popleft()
                if key in seen:
                    continue
                seen.add(key)
                result.append(key)
                children = {row["callee"] for row in self.outgoing[key].values()} & component
                remaining.extend(sorted(children - seen, key=rank))
        return result

    def proposal(self, caller, row, materials):
        callee = self.nodes.get(row.get("callee"))
        node = self.nodes[caller]
        loc = node["source"]
        return (row.get("caller") == caller and callee
                and callee["status"] in ("definition", "reference_declaration", "syntax_fallback")
                and row.get("binding_kind") in ("direct", "indirect_bound")
                and row.get("path") == materials.alias(node["library"], loc["path"])
                and isinstance(row.get("site_id"), str) and type(row.get("column")) is int
                and type(row.get("line")) is int and loc["line"] <= row["line"] <= loc["end_line"])
