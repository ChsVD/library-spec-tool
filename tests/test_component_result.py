"""Cross-component grounding, restart and stage-three compatibility."""
import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from stage2.inputs import digest
from stage2.result import function_draft, read_checkpoint, read_stage2, require_finished
from stage2_component.history import history_context, lower_spec_versions, save_snapshot
from stage2_component.result import (draft_version, effective_publications, packet_for, project_functions, reflect,
                                     validate_checkpoint)
from stage3.offline import import_needs


def fixture():
    calls = {key: {"caller": caller, "callee": callee, "kind": "internal"}
             for key, caller, callee in [("AB", "A", "B"), ("BC", "B", "C"),
                                        ("CB", "C", "B"), ("CD", "C", "D")]}
    components = {}
    for cid, members in [("upper", ["A"]), ("cycle", ["B", "C"]), ("leaf", ["D"])]:
        supplies = [{"call_ids": [key], "condition": "success", "available": "n > 0", "needed": "n writable bytes"}
                    for key, call in calls.items() if call["caller"] in members]
        conditional = cid != "leaf"
        review = {"component_id": cid, "tag": "initial", "status": "conditional" if conditional else "approved",
                  "reason": "仅待下层兑现：所需存储。" if conditional else "", "feedback": [], "questions": []}
        row = {"members": members, "specs": {ident: {"signature": ident + "(n)", "pre_condition": "n > 0",
               "post_condition": "returns n writable bytes"} for ident in members}, "supplies": supplies,
               "status": review["status"], "review": review, "material_references": []}
        row["draft_version"] = draft_version(row)
        row["reviews"] = [{"task_id": cid, "review": review, "draft_version": row["draft_version"],
                           "incoming_versions": {}}]
        components[cid] = row
    for row in components.values():
        row["reviews"][0]["incoming_versions"] = {
            key: digest({field: supply[field] for field in ("condition", "available", "needed")})
            for parent in components.values() for supply in parent["supplies"] for key in supply["call_ids"]
            if calls[key]["callee"] in row["members"] and calls[key]["caller"] not in row["members"]}
    graph = SimpleNamespace(outgoing={ident: {key: call for key, call in calls.items() if call["caller"] == ident}
                                     for ident in "ABCD"})
    return {"implementation": "stage2_component", "schema_version": 1, "components": components,
            "run": {"phase": "reflecting"}, "calls": calls}, graph


class Model:
    def __init__(self, weak=False):
        self.calls = []
        self.weak = weak

    def __call__(self, role, cid):
        def run(messages, *, timeout):
            assert role == "reverse"
            packet = json.loads(messages[1]["content"])
            self.calls.append((cid, packet))
            assert set(packet) == {"pairs"}
            assert "可用工具 read" not in messages[0]["content"]
            report = {"status": "conditional", "reason": "missing storage guarantee"} if self.weak else {"status": "approved"}
            return json.dumps({"tool": "finish", "report": report})
        return run


def bind_snapshot(state, cid):
    row = state["components"][cid]
    owner = {member: group for group, component in state["components"].items() for member in component["members"]}
    row["published_supplies"] = {key: digest({field: supply[field] for field in ("condition", "available", "needed")})
                                 for supply in row["supplies"] for key in supply["call_ids"]}
    snapshot_id = save_snapshot(row, task_id=cid, tag="initial", input_versions={
        "incoming_versions": row["reviews"][0]["incoming_versions"],
        "lower_spec_versions": lower_spec_versions(cid, state["components"], owner, state["calls"])})
    row["reviews"][0]["snapshot_id"] = snapshot_id


class ComponentResultTests(unittest.TestCase):
    def run_reverse(self, state, graph, model=None, checkpoint=None):
        model = model or Model()
        reflect(state, graph, SimpleNamespace(paths={}, contracts={}), model, timeout=2, on_checkpoint=checkpoint)
        return model

    def test_scc_is_one_grounding_unit_and_internal_pairs_are_excluded(self):
        state, graph = fixture()
        model = self.run_reverse(state, graph)
        self.assertEqual([cid for cid, _ in model.calls], ["cycle", "upper"])
        self.assertTrue(all(row["final_status"] == "approved" for row in state["components"].values()))
        self.assertEqual(model.calls[0][1]["pairs"][0]["verified_spec"]["signature"], "D(n)")
        self.assertEqual(len(model.calls[0][1]["pairs"]), 1)
        self.assertEqual(set(model.calls[0][1]["pairs"][0]), {"supply", "verified_spec"})

    def test_missing_or_failed_lower_cannot_unlock_parent(self):
        state, graph = fixture()
        model = self.run_reverse(state, graph, Model(weak=True))
        self.assertEqual([cid for cid, _ in model.calls], ["cycle"])
        self.assertEqual(state["components"]["upper"]["final_status"], "conditional")
        state["components"]["leaf"]["status"] = "blocked"
        self.assertEqual(self.run_reverse(state, graph).calls, [])

    def test_other_conditions_survive_successful_matching(self):
        state, graph = fixture()
        state["components"]["cycle"]["review"]["reason"] = "environment assumption still pending"
        self.run_reverse(state, graph)
        self.assertEqual(state["components"]["cycle"]["final_status"], "conditional")
        self.assertEqual(state["components"]["upper"]["final_status"], "conditional")

    def test_group_internal_references_do_not_discharge_a_condition(self):
        state, graph = fixture()
        row = state["components"]["cycle"]
        row["supplies"] = [supply for supply in row["supplies"] if supply["call_ids"] != ["CD"]]
        row["draft_version"] = draft_version(row)
        row["reviews"][0]["draft_version"] = row["draft_version"]
        model = self.run_reverse(state, graph)
        self.assertEqual(model.calls, [])
        self.assertEqual(row["final_status"], "conditional")

    def test_genuine_blocked_verdict_is_preserved(self):
        state, graph = fixture()
        row = state["components"]["cycle"]
        row["status"] = row["review"]["status"] = "blocked"
        row["review"]["reason"] = "valid input violates the promised result"
        self.assertEqual(self.run_reverse(state, graph).calls, [])
        self.assertEqual(row["final_status"], "blocked")
        self.assertEqual(row["final_reason"], row["review"]["reason"])

    def test_reflect_discards_old_refuted_publications_and_their_transitive_dependents(self):
        state, graph = fixture()
        rows = state["components"]
        for cid in rows:
            bind_snapshot(state, cid)
        rows["upper"].update(status="blocked")
        rows["upper"]["review"].update(status="blocked", reason="counterexample refutes AB supply")
        self.assertTrue(rows["upper"]["published_supplies"])
        self.assertTrue(rows["cycle"]["published_supplies"])
        self.assertEqual(self.run_reverse(state, graph).calls, [])
        self.assertEqual(rows["upper"]["final_status"], "blocked")
        self.assertEqual(rows["cycle"]["final_status"], "conditional")
        self.assertEqual(rows["leaf"]["final_status"], "conditional")

        # A new review can prove the leaf spec independently of the withdrawn facts.
        leaf = rows["leaf"]
        incoming = {"CD": None}
        snapshot_id = save_snapshot(leaf, task_id="leaf-recheck", tag="upstream_change",
                                    input_versions={"incoming_versions": incoming, "lower_spec_versions": {}})
        approval = {"component_id": "leaf", "status": "approved", "tag": "upstream_change", "reason": "all inputs covered"}
        leaf["review"] = approval
        leaf["reviews"].append({"task_id": "leaf-recheck", "review": approval, "snapshot_id": snapshot_id,
                                "draft_version": leaf["draft_version"], "incoming_versions": incoming})
        self.assertEqual(self.run_reverse(state, graph).calls, [])
        self.assertEqual(rows["leaf"]["final_status"], "approved")
        self.assertEqual(rows["cycle"]["final_status"], "conditional")

    def test_reflect_runtime_pause_preserves_earlier_incoming_evidence(self):
        state, graph = fixture()
        for cid in state["components"]:
            bind_snapshot(state, cid)
        state["components"]["upper"]["status"] = "incomplete"
        self.assertEqual([cid for cid, _ in self.run_reverse(state, graph).calls], ["cycle"])
        self.assertEqual(state["components"]["cycle"]["final_status"], "approved")
        self.assertEqual(state["components"]["leaf"]["final_status"], "approved")

    def test_reflect_rejects_publication_grounded_with_missing_input_when_input_returns(self):
        state, graph = fixture()
        rows = state["components"]
        for cid in rows:
            bind_snapshot(state, cid)
        rows["cycle"]["published_incoming_versions"] = {"AB": None}
        self.assertTrue(rows["upper"]["published_supplies"])
        self.assertEqual(self.run_reverse(state, graph).calls, [])
        self.assertEqual(rows["leaf"]["final_status"], "conditional")

    def test_publication_bound_to_missing_input_uses_effective_upstream_version(self):
        rows = {
            "upper": {"status": "blocked", "published_supplies": {"AB": "old-upper"}},
            "middle": {"status": "approved", "published_supplies": {"BC": "old-middle"},
                       "published_incoming_versions": {"AB": "old-upper"}},
            "lower": {"status": "approved", "published_supplies": {"CD": "current-lower"},
                      "published_incoming_versions": {"BC": None}},
        }
        self.assertEqual(effective_publications(rows), {"CD": "current-lower"})

    def test_current_forward_approval_is_not_reopened_by_reverse(self):
        state, graph = fixture()
        row = state["components"]["cycle"]
        row["status"] = row["review"]["status"] = "approved"
        model = self.run_reverse(state, graph, Model(weak=True))
        self.assertEqual(row["final_status"], "approved")
        self.assertNotIn("cycle", [cid for cid, _ in model.calls])

    def test_restart_reuses_only_grounded_matching_inputs(self):
        state, graph = fixture()
        snapshots = []
        self.run_reverse(state, graph, checkpoint=lambda: snapshots.append(copy.deepcopy(state)))
        resumed = snapshots[0]
        self.assertEqual([cid for cid, _ in self.run_reverse(resumed, graph).calls], ["upper"])
        self.assertEqual(self.run_reverse(resumed, graph).calls, [])
        leaf = resumed["components"]["leaf"]
        leaf["specs"]["D"]["post_condition"] = "only one byte"
        leaf["draft_version"] = draft_version(leaf)
        leaf["reviews"][0]["draft_version"] = leaf["draft_version"]
        self.assertIn("cycle", [cid for cid, _ in self.run_reverse(resumed, graph).calls])

    def test_tracked_approval_is_revalidated_against_changed_lower_spec(self):
        state, graph = fixture()
        row = state["components"]["cycle"]
        row["status"] = row["review"]["status"] = "approved"
        bind_snapshot(state, "cycle")
        leaf = state["components"]["leaf"]
        leaf["specs"]["D"]["post_condition"] = "one writable byte"
        leaf["draft_version"] = leaf["reviews"][0]["draft_version"] = draft_version(leaf)
        model = self.run_reverse(state, graph, Model(weak=True))
        self.assertEqual([cid for cid, _ in model.calls], ["cycle"])
        self.assertEqual(row["final_status"], "conditional")
        self.assertEqual(self.run_reverse(state, graph, Model()).calls, [])

    def test_reverse_explicitly_resolves_only_grounded_direct_lower_issue(self):
        state, graph = fixture()
        row = state["components"]["cycle"]
        issue = {"kind": "proof_gap", "requirement": "capacity", "call_ids": ["CD"], "reason": "lower storage guarantee"}
        row["issues"] = {"gap": {**issue, "status": "open"}}
        row["review"]["issues"] = [issue]
        bind_snapshot(state, "cycle")
        reverse_calls = []
        def model(role, cid):
            def run(messages, *, timeout):
                packet = json.loads(messages[1]["content"])
                reverse_calls.append(cid)
                report = {"status": "approved"}
                if cid == "cycle":
                    self.assertEqual(packet["issues"]["gap"]["call_ids"], ["CD"])
                    self.assertEqual(packet["pairs"][0]["call_ids"], ["CD"])
                    report["issue_updates"] = [{"issue_id": "gap", "status": "resolved", "reason": "D guarantees n writable bytes"}]
                return json.dumps({"tool": "finish", "report": report})
            return run
        self.run_reverse(state, graph, model)
        self.assertEqual(row["final_status"], "approved")
        self.assertEqual(history_context(row)["reverse_issue_updates"]["gap"]["status"], "resolved")
        self.assertEqual(reverse_calls, ["cycle", "upper"])
        reverse_calls.clear()
        self.run_reverse(state, graph, model)
        self.assertEqual(reverse_calls, [])
        state["components"]["leaf"]["status"] = "blocked"
        self.run_reverse(state, graph, model)
        self.assertEqual(row["final_status"], "conditional")
        self.assertEqual(history_context(row)["reverse_issue_updates"], {})
        self.assertEqual(row["issues"]["gap"]["status"], "open")

    def test_tracked_common_needs_change_invalidates_review(self):
        state, graph = fixture()
        row = state["components"]["leaf"]
        bind_snapshot(state, "leaf")
        row["common_needs"] = [{"kind": "lemma", "need": "unreviewed bound"}]
        self.run_reverse(state, graph)
        self.assertEqual(row["final_status"], "conditional")
        with self.assertRaisesRegex(ValueError, "current snapshot"):
            validate_checkpoint(state)

    def test_stale_review_is_not_verified_evidence(self):
        state, graph = fixture()
        state["components"]["leaf"]["specs"]["D"]["post_condition"] = "changed"
        self.assertEqual(self.run_reverse(state, graph).calls, [])
        self.assertEqual(state["components"]["leaf"]["final_status"], "conditional")

    def test_stage_three_reads_member_body_with_shared_group_verdict(self):
        state, graph = fixture()
        row = state["components"]["cycle"]
        row["common_needs"] = [{"kind": "lemma", "use": "allocation", "need": "size bound", "evidence": []}]
        project_functions(state, graph)
        b, c = function_draft(state, "B"), function_draft(state, "C")
        self.assertEqual(b["symbols"], "B(n)")
        self.assertEqual(c["symbols"], "C(n)")
        self.assertEqual(b["component_review"], c["component_review"])
        self.assertEqual([item["call_id"] for item in b["call_requirements"]], ["BC"])
        self.assertEqual([item["call_id"] for item in c["call_requirements"]], ["CB", "CD"])
        needs = import_needs(state)
        self.assertEqual([need["function_id"] for need in needs], ["B"])
        self.assertEqual(needs[0]["original"]["component_id"], "cycle")
        self.assertEqual(needs[0]["original"]["owner_scope"], "component")
        self.assertEqual(needs[0]["original"]["primary_function_id"], "B")
        self.assertNotIn("spec", state["functions"]["B"])
        with self.assertRaises(ValueError):
            require_finished(state)
        state["run"]["phase"] = "done"
        require_finished(state)

    def test_reader_retains_physical_digest_and_does_not_rewrite_input(self):
        state, _ = fixture()
        with TemporaryDirectory() as directory:
            path = Path(directory) / "stage2.json"
            original = json.dumps(state).encode()
            path.write_bytes(original)
            loaded, fingerprint = read_checkpoint(path)
            from hashlib import sha256
            self.assertEqual(fingerprint, sha256(original).hexdigest())
            self.assertEqual(path.read_bytes(), original)
            self.assertEqual(loaded["functions"]["B"]["component_id"], "cycle")

    def test_bound_reader_verifies_frozen_bytes_and_restores_graph(self):
        from hashlib import sha256
        from stage3.evidence import load_evidence
        state, graph = fixture()
        state["run"]["phase"] = "done"
        state["components"]["cycle"]["common_needs"] = [
            {"kind": "lemma", "use": "allocation", "need": "storage size bound", "evidence": []}]
        graph.groups = {cid: row["members"] for cid, row in state["components"].items()}
        graph.fields = lambda: {"calls": state["calls"], "scope": {"function_ids": list("ABCD")}}
        graph.check_frozen = lambda run: self.assertEqual(run["graph_sha256"], "graph-hash")
        with TemporaryDirectory() as directory:
            root = Path(directory)
            baseline = root / "stage1.json"
            baseline.write_text("{}")
            frozen_path = root / "frozen.json"
            frozen = {"implementation": "stage2", "schema_version": 1,
                      "identity": {"stage1_sha256": "baseline-hash"},
                      "records": {ident: {"discovery": {}} for ident in "ABCD"},
                      "external_materials": {"background/a": {"path": "/a", "sha256": "a"}},
                      "run": {"phase": "writing", "graph_sha256": "graph-hash"}}
            frozen_path.write_text(json.dumps(frozen))
            state.update(frozen_source=str(frozen_path), frozen_sha256=sha256(frozen_path.read_bytes()).hexdigest(),
                         stage1_result=str(baseline), identity={"stage1_sha256": "baseline-hash"}, graph_sha256="graph-hash")
            path = root / "stage2.json"
            path.write_text(json.dumps(state))
            original = frozen_path.read_bytes()
            baseline_data = {"libraries": {}, "graph": {"nodes": {ident: {"name": ident} for ident in "ABCD"}},
                             "provenance": {"snapshot_files": []}}
            with patch("stage1.result.read_stage1", return_value=(baseline_data, "baseline-hash")), patch(
                    "stage2.graph.WorkGraph.from_records", return_value=graph):
                loaded, _ = read_stage2(path)
                self.assertEqual(function_draft(loaded, "C")["component_id"], "cycle")
                self.assertEqual(loaded["external_materials"], frozen["external_materials"])
                self.assertEqual(frozen_path.read_bytes(), original)
                # Exercise the production Stage 3 entry, beyond offline import.
                evidence = load_evidence(path)
                need, = evidence.needs.values()
                self.assertEqual(need["function_id"], "B")
                self.assertEqual(need["original"]["component_id"], "cycle")
                self.assertEqual(evidence.blocked_functions, [])
                frozen_path.write_bytes(original + b"\n")
                with self.assertRaisesRegex(ValueError, "frozen checkpoint differs"):
                    read_stage2(path)

    def test_invalid_membership_and_version_are_rejected(self):
        state, _ = fixture()
        state["components"]["leaf"]["members"].append("B")
        with self.assertRaises(ValueError):
            validate_checkpoint(state)

    def test_singular_supplies_and_stale_entry_attribution(self):
        state, graph = fixture()
        for row in state["components"].values():
            for supply in row["supplies"]:
                supply["call_id"] = supply.pop("call_ids")[0]
            row["draft_version"] = draft_version(row)
            row["reviews"][0]["draft_version"] = row["draft_version"]
        self.assertEqual([cid for cid, _ in self.run_reverse(state, graph).calls], ["cycle", "upper"])
        state["components"]["leaf"]["reviews"][0]["stale"] = True
        self.assertEqual(self.run_reverse(state, graph).calls, [])
        state, _ = fixture()
        state["components"]["leaf"]["draft_version"] = "bad"
        with self.assertRaises(ValueError):
            validate_checkpoint(state)


if __name__ == "__main__":
    unittest.main()
