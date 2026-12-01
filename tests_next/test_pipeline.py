"""Exercise the new pipeline with fixed model actions through its normal entry."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

from stage1.graph import compute_scope
from stage1.inputs import sha256
from stage2_next.pipeline import run
from stage3.evidence import load_evidence


def finish(report):
    return json.dumps({"tool": "finish", "report": report})


class PipelineTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.stage1 = self.root / "graph/stage1.json"
        self.source = self.stage1.parent / "project/target"
        self.source.mkdir(parents=True)
        self.output = self.root / "specs"
        self.nodes, self.edges = {}, {}
        self.events = []
        self.reviews = {}
        self.interrupt = None
        self.slow = None
        self.common_need = None

    def define(self, ident, lines):
        path = self.source / f"{ident}.c"
        path.write_text("\n".join(lines) + "\n")
        self.nodes[ident] = {"id": ident, "name": ident, "symbol": ident, "type": "int(void)",
                             "library": "target", "status": "definition", "linkage": "external",
                             "source": {"path": path.name, "line": 1, "column": 1, "end_line": len(lines)}}

    def edge(self, caller, callee, *lines):
        source = (self.source / f"{caller}.c").read_text().splitlines()
        self.edges[caller + "->" + callee] = {"caller": caller, "callee": callee, "callsites": [
            {"path": caller + ".c", "line": line, "column": source[line - 1].index(callee + "(") + 1,
             "kind": "direct", "evidence": "fixture", "site_id": f"{caller}-{line}"} for line in lines]}

    def snapshot(self):
        graph = {"nodes": self.nodes, "edges": self.edges, "external_calls": [], "analysis_gaps": []}
        self.stage1.write_text(json.dumps({
            "schema_version": 1, "status": "analysis_completed", "configuration": "fixture",
            "libraries": {"target": {"snapshot_root": "project/target"}},
            "graph": graph, "scope": compute_scope(graph, ["entry"]), "coverage": {"translation_units": []},
            "provenance": {"snapshot_files": [{"path": "target/" + path.name, "sha256": sha256(path)}
                                              for path in sorted(self.source.glob("*.c"))]},
        }))

    def factory(self, role, ident):
        def model(messages, *, timeout):
            packet = json.loads(messages[1]["content"])
            kind = packet["task"]["kind"]
            self.events.append((kind, ident, packet))
            if self.interrupt == (kind, ident):
                raise KeyboardInterrupt
            if self.slow == (kind, ident):
                time.sleep(timeout + 1)
            if role == "edge":
                return finish({"function_coverage": {"status": "complete", "evidence": ["body"]}})
            drafted = {"signature": f"int {ident}(void)", "pre_condition": "fixture condition",
                       "post_condition": "correct bytes" if kind == "revise" else "returns normally"}
            if kind == "write":
                needs = []
                if ident == self.common_need:
                    needs = [{"kind": "definition", "use": "result", "need": "fixture definition",
                              "evidence": [{k: packet["source"][k] for k in ("path", "start", "end")}]}]
                return finish({"spec": drafted, "common_needs": needs,
                               "supplies": [{"call_ids": [key], "condition": str(packet["outgoing"][key]["location"]["line"]),
                                             "available": "input", "needed": "16 writable bytes"}
                                            for key in packet["required_call_ids"]]})
            if kind == "revise":
                return finish({"spec": drafted})
            result = self.reviews.get(ident, "approved") if packet["spec"]["post_condition"] != "correct bytes" else "approved"
            return finish({"status": result, "reason": "fixture reviewed",
                           "issues": [] if result == "approved" else [
                               {"clause": "post_condition", "detail": "supply consequence on legal fixture path",
                                "call_ids": list(packet["incoming"])[:1]}]})
        return model

    def run_stage(self, **options):
        return run(stage1_result=self.stage1, output=self.output, model_factory=self.factory, workers=1, **options)

    def test_frozen_graph_omits_confirmed_noncall_from_writer_and_preserves_neighbor(self):
        self.define("entry", ["void entry(void) {", "    HOOK(); cb();", "}"])
        self.snapshot()
        snapshot = json.loads(self.stage1.read_text())
        for column, site in [(5, "hook"), (13, "callback")]:
            location = {"path": "entry.c", "line": 2, "column": column, "site_id": site}
            snapshot["graph"]["analysis_gaps"].append({"caller": "entry", "location": location})
        self.stage1.write_text(json.dumps(snapshot))
        discovery = {"sites": {"hook": {"status": "no_call", "location": {
            "path": "project/target/entry.c", "line": 2, "column": 5}}},
            "proposals": [], "gaps": [], "function_coverage": {"status": "complete"}}
        with patch("stage2_next.discovery.discover", return_value=discovery):
            state = self.run_stage()
        self.assertEqual([row["location"]["column"] for row in state["calls"].values()], [13])
        self.assertEqual([row["location"]["site_id"] for row in state["analysis_gaps"]], ["callback"])
        writer = next(packet for kind, _, packet in self.events if kind == "write")
        self.assertEqual(writer["required_call_ids"], list(state["calls"]))
        self.assertEqual(state["accepted_edges"], {})

    def test_freeze_then_merge_multiple_supplies_and_only_revise_callee(self):
        self.define("entry", ["int entry(void) {", "    left();", "    return right();", "}"])
        self.define("left", ["int left(void) {", "    bottom();", "    return bottom();", "}"])
        self.define("right", ["int right(void) {", "    return bottom();", "}"])
        self.define("bottom", ["int bottom(void) { return 0; }"])
        self.edge("entry", "left", 2)
        self.edge("entry", "right", 3)
        self.edge("left", "bottom", 2, 3)
        self.edge("right", "bottom", 2)
        self.snapshot()
        self.common_need = "bottom"
        self.reviews["bottom"] = "revise"
        self.output.mkdir()
        state = self.run_stage()
        kinds = [(kind, ident) for kind, ident, _ in self.events]
        self.assertEqual(kinds[0], ("discover", "entry"))
        self.assertCountEqual(kinds[:4], [("discover", ident) for ident in ("entry", "left", "right", "bottom")])
        first = next(packet for kind, ident, packet in self.events if (kind, ident) == ("write", "bottom"))
        self.assertCountEqual([(row["caller"], row["supply"]["condition"]) for row in first["incoming"].values()],
                              [("left", "2"), ("left", "3"), ("right", "2")])
        self.assertEqual([item for item in kinds if item[0] == "revise"], [("revise", "bottom")])
        self.assertTrue(all(row["status"] == "approved" for row in state["functions"].values()))
        self.assertEqual(state["functions"]["bottom"]["spec"]["post_condition"], "correct bytes")
        self.assertNotIn("call_checks", state)
        stage3 = load_evidence(self.output / "stage2.json")
        need, = stage3.needs.values()
        self.assertEqual(need["status"], "approved")
        self.assertEqual(len(need["calls"]), 3)
        self.assertTrue(all(not row["checks"] for row in need["calls"]))
        self.assertEqual(self.run_stage(resume=True), state)

    def test_recursive_group_review_waits_for_peer_and_block_is_local(self):
        self.define("entry", ["int entry(void) {", "    return peer();", "}"])
        self.define("peer", ["int peer(void) {", "    return entry();", "}"])
        self.edge("entry", "peer", 2)
        self.edge("peer", "entry", 2)
        self.snapshot()
        self.reviews["peer"] = "blocked"
        state = self.run_stage()
        kinds = [kind for kind, _, _ in self.events]
        self.assertEqual(kinds, ["discover", "discover", "write", "write", "review", "review"])
        self.assertTrue(all(all(row["supply"] for row in packet["incoming"].values())
                            for kind, _, packet in self.events if kind == "review"))
        self.assertEqual(state["functions"]["entry"]["status"], "approved")
        self.assertEqual(state["functions"]["peer"]["status"], "blocked")
        self.assertEqual(state["status"], "partial")

    def test_resume_skips_discovery_and_keeps_supplies_after_interruption(self):
        self.define("entry", ["int entry(void) {", "    return peer();", "}"])
        self.define("peer", ["int peer(void) { return 0; }"])
        self.edge("entry", "peer", 2)
        self.snapshot()
        self.interrupt = ("review", "entry")
        with self.assertRaises(KeyboardInterrupt):
            self.run_stage()
        recorded = json.loads((self.output / "stage2.json").read_text())
        self.assertEqual(recorded["run"]["phase"], "writing")
        self.assertEqual(recorded["run"]["inflight"], [])
        self.interrupt = None
        self.events.clear()
        result = self.run_stage(resume=True)
        self.assertNotIn("discover", [kind for kind, _, _ in self.events])
        self.assertEqual(recorded["run"]["graph_sha256"], result["run"]["graph_sha256"])
        self.assertEqual(result["functions"]["entry"]["supplies"], recorded["records"]["entry"]["draft"]["supplies"])

    def test_source_discovery_through_entry_admits_a_new_target(self):
        self.define("entry", ["int entry(void) {", "    return leaf();", "}"])
        self.define("leaf", ["int leaf(void) { return 0; }"])
        self.snapshot()
        fallback = self.factory

        def factory(role, ident):
            def model(messages, *, timeout):
                if (role, ident) != ("edge", "entry"):
                    return fallback(role, ident)(messages, timeout=timeout)
                packet = json.loads(messages[1]["content"])
                self.assertEqual(packet["known_calls"], [])
                site_id, = packet["open_sites"]
                self.assertEqual(packet["definition_candidates"]["leaf"]["name"], "leaf")
                path = packet["source"]["path"]
                connection = {"path": path, "start": 2, "end": 2}
                hint = packet["source_hints"][0]
                return finish({
                    "source_candidates": [{"site_id": site_id, "callee": "leaf", "binding_kind": "direct",
                                           "condition": "on entry", "reason": "visible direct call",
                                           "binding_evidence": [connection], "evidence": [connection,
                                               {k: hint[k] for k in ("path", "start", "end")}]}],
                    "site_results": [{"site_id": site_id, "status": "complete", "reason": "direct",
                                      "evidence": [connection]}],
                    "function_coverage": {"status": "complete", "evidence": ["body"]},
                })
            return model

        self.factory = factory
        with patch("stage2_next.discovery.source_syntax", side_effect=lambda path, _: (
                ([[2, 12, "leaf"]] if path.name == "entry.c" else []), [])):
            state = self.run_stage()
        self.assertEqual(set(state["functions"]), {"entry", "leaf"})
        proposed, = state["accepted_edges"].values()
        self.assertEqual((proposed["caller"], proposed["callee"]), ("entry", "leaf"))
        self.assertEqual(state["functions"]["leaf"]["status"], "approved")

    def test_written_builtin_binding_is_reused_during_review_and_revision(self):
        self.define("entry", ["int entry(void) { return 0; }"])
        self.snapshot()
        self.reviews["entry"] = "revise"
        binding = {"rules": {"digest": {"operations": {"op": {"requires": "x", "ensures": "y"}}}},
                   "calls": {"one": {"status": "matched", "version": 3}}, "gaps": []}
        with patch("stage2_next.pipeline.BuiltinContracts.collect", return_value=binding) as collect:
            result = self.run_stage()
        self.assertEqual(collect.call_count, 1)
        self.assertEqual([packet["builtins"] for kind, _, packet in self.events if kind != "discover"],
                         [binding, binding, binding, binding])
        self.assertEqual(result["records"]["entry"]["builtin"], binding)

    def test_resume_rejects_changed_consulted_function_source(self):
        self.define("entry", ["int entry(void) { return 0; }"])
        self.snapshot()
        self.run_stage()
        checkpoint = self.output / "stage2.json"
        unchanged = checkpoint.read_bytes()
        (self.source / "entry.c").write_text("int entry(void) { return 1; }\n")
        with self.assertRaisesRegex(ValueError, "pinned material changed"):
            self.run_stage(resume=True)
        self.assertEqual(checkpoint.read_bytes(), unchanged)

    def test_capped_scope_only_reports_missing_supply_from_admitted_callers(self):
        self.define("entry", ["int entry(void) {", "    available();", "    return stalled();", "}"])
        self.define("available", ["int available(void) {", "    return bottom();", "}"])
        self.define("stalled", ["int stalled(void) {", "    return bottom();", "}"])
        self.define("bottom", ["int bottom(void) {", "    return outside();", "}"])
        self.define("outside", ["int outside(void) {", "    return bottom();", "}"])
        self.edge("entry", "available", 2)
        self.edge("entry", "stalled", 3)
        self.edge("available", "bottom", 2)
        self.edge("stalled", "bottom", 2)
        self.edge("bottom", "outside", 2)
        self.edge("outside", "bottom", 2)
        self.snapshot()
        self.common_need = "bottom"
        self.slow = ("write", "stalled")

        state = self.run_stage(stop_after_functions=4, first_draft_seconds=1.0)

        self.assertEqual(set(state["records"]), {"entry", "available", "stalled", "bottom"})
        incoming = {site["caller"]: key for key, site in state["calls"].items() if site["callee"] == "bottom"}
        self.assertEqual(incoming.keys(), {"available", "stalled", "outside"})
        for kind in ("write", "review"):
            packet = next(packet for action, ident, packet in self.events if (action, ident) == (kind, "bottom"))
            self.assertEqual(packet["incoming"].keys(), {incoming["available"], incoming["stalled"]})
            self.assertIsNotNone(packet["incoming"][incoming["available"]]["supply"])
            missing = packet["incoming"][incoming["stalled"]]
            self.assertIsNone(missing["supply"])
            self.assertIn("missing", missing)
        self.assertTrue(state["records"]["stalled"]["first_draft_expired"])
        self.assertEqual(state["functions"]["bottom"]["unverified_dependencies"], [incoming["stalled"]])
        need, = load_evidence(self.output / "stage2.json").needs.values()
        self.assertEqual(need["unverified_dependencies"], [incoming["stalled"]])

    def test_first_draft_timeout_does_not_block_downstream_write(self):
        self.define("entry", ["int entry(void) {", "    return peer();", "}"])
        self.define("peer", ["int peer(void) { return 0; }"])
        self.edge("entry", "peer", 2)
        self.snapshot()
        self.slow = ("write", "entry")
        state = self.run_stage(first_draft_seconds=1.0)
        self.assertTrue(state["records"]["entry"]["first_draft_expired"])
        self.assertEqual(state["records"]["entry"]["spent_seconds"], 1)
        self.assertEqual(state["functions"]["entry"]["status"], "pending")
        self.assertEqual(state["functions"]["peer"]["status"], "approved")
        packet = next(packet for kind, ident, packet in self.events if (kind, ident) == ("write", "peer"))
        parent, = packet["incoming"].values()
        self.assertIsNone(parent["supply"])
        self.assertEqual(parent["caller"], "entry")
        self.assertIn("missing", parent)


if __name__ == "__main__":
    unittest.main()
