"""Fixed responses through the production stage-two entry and checkpoint."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from stage1.graph import compute_scope, function_id
from stage1.inputs import sha256
from stage2.contract_store import ContractStore
from stage2.contract_tools import ContractLog
from stage2.incremental_schedule import IncrementalSchedule
from stage2.materials import Materials
from stage2.pipeline import audit_calls, run
from stage2.schedule import plan
from stage3.evidence import load_evidence


def finish(report):
    return json.dumps({"tool": "finish", "report": report})


class IncrementalScheduleTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.stage1 = self.root / "stage1" / "stage1.json"
        self.output = self.root / "stage2"
        self.source = self.stage1.parent / "project" / "target"
        self.source.mkdir(parents=True)
        self.events = []
        self.interrupt = None
        self.interrupt_requirement = None
        self.repair = "caller_requirement"
        self.reject = False
        self.close_obligation = False
        self.edit_body_call = False
        self.reject_body_call = False
        self.common_need_owner = "entry"
        self.conflicting_demand = "original demand"
        self.revised_demand = "fixed demand"
        self.graph = {"nodes": {}, "edges": {}, "external_calls": [], "analysis_gaps": []}

    def function(self, name, lines):
        target = self.source / f"{name}.c"
        target.write_text("\n".join(lines) + "\n")
        self.graph["nodes"][name] = {
            "id": name, "name": name, "symbol": name, "type": "int (void)", "library": "target",
            "status": "definition",
            "source": {"path": target.name, "line": 1, "column": 1, "end_line": len(lines)},
        }

    def edge(self, caller, callee, *lines):
        self.graph["edges"][f"{caller}-{callee}"] = {
            "caller": caller, "callee": callee, "callsites": [
                {"path": f"{caller}.c", "line": line, "column": 5, "kind": "direct",
                 "evidence": "fixture", "site_id": f"{caller}-{callee}-{line}"}
                for line in lines],
        }

    def prepare(self, entries=("entry",), *, units=None):
        raw = self.stage1.with_name("clang.json")
        if units is None:
            units = [{"source": str(file), "declarations": {}, "calls": [],
                      "value_flow": {"slots": {}, "writes": []}} for file in sorted(self.source.iterdir())]
        raw.write_text(json.dumps({"units": units}))
        self.stage1.write_text(json.dumps({
            "schema_version": 1, "status": "analysis_completed", "configuration": "fixture",
            "libraries": {"target": {"snapshot_root": "project/target"}},
            "scope": compute_scope(self.graph, entries), "graph": self.graph, "coverage": {"translation_units": []},
            "provenance": {"raw_graph": raw.name, "raw_graph_sha256": sha256(raw),
                           "snapshot_files": [{"path": "target/" + file.name, "sha256": sha256(file)}
                                              for file in sorted(self.source.iterdir())]},
        }))

    def set_up_calls(self):
        self.function("entry", ["int entry(void) {", "    helper();", "    return helper();", "}"])
        self.function("helper", ["int helper(void) { return 1; }"])
        self.edge("entry", "helper", 2, 3)
        self.prepare()

    def set_up_propagation(self):
        self.function("entry", ["int entry(void) {", "    helper();", "    return helper();", "}"])
        self.function("helper", ["int helper(void) {", "    leaf_a();", "    return leaf_b();", "}"])
        self.function("leaf_a", ["int leaf_a(void) { return 1; }"])
        self.function("leaf_b", ["int leaf_b(void) { return 1; }"])
        self.edge("entry", "helper", 2, 3)
        self.edge("helper", "leaf_a", 2)
        self.edge("helper", "leaf_b", 3)
        self.prepare()

    def factory(self, role, ident):
        def model(messages, timeout):
            packet = json.loads(messages[1]["content"])
            task = packet["task"]
            kind = task["kind"]
            self.events.append((role, kind, ident, task.get("call_id"), packet))
            if self.interrupt == (kind, ident):
                if self.interrupt_requirement is None or any(
                        (row["requirement"] or {}).get("needed") == self.interrupt_requirement
                        for row in packet.get("audit_calls", {}).values()):
                    raise KeyboardInterrupt
            if role == "edge":
                if ident.startswith("fn-") and len(messages) == 2:
                    return json.dumps({"tool": "trace_targets", "sites": []})
                node = self.graph["nodes"][ident]
                ref = {"path": "project/target/" + node["source"]["path"], "start": node["source"]["line"], "end": node["source"]["end_line"]}
                return finish({"bindings": [], "notes": [], "function_coverage": {
                    "status": "complete", "reason": "fixture function calls enumerated", "evidence": [ref]}})
            source = packet["source"][ident]
            evidence = [{key: source[key] for key in ("path", "start", "end")}]
            if kind == "revise_requirement":
                requirement = {**packet["original_requirement"], "needed": self.revised_demand}
                return finish({"status": "revise", "reason": "limit demand to this branch", "cases": ["default"],
                               "evidence": evidence, "call_id": task["call_id"], "requirement": requirement})
            if role == "write":
                draft = {"function_id": ident, "purpose": "fixture", "symbols": "none",
                         "cases": [{"name": "default", "with": "none", "require": "true",
                                    "ensure": "corrected return" if kind == "revise_body" else "normal return"}],
                         "assumptions": [], "uncovered": [], "evidence": evidence,
                         "common_needs": [{"kind": "definition", "use": "result", "need": "fixture definition",
                                           "evidence": evidence}] if ident == self.common_need_owner else [],
                         "call_requirements": [
                             {"call_id": key, "condition": "true", "available": "fixture resource",
                              "needed": "corrected first exit" if (kind == "revise_body" and self.edit_body_call
                                                                 and call["callee"] == "leaf_a")
                              else "original demand"} for key, call in task["outgoing"].items()]}
                return finish({"functions": [draft], "edge_proposals": []})
            functions = [{"function_id": key, "status": "approved", "reason": "reviewed fixture body",
                          "open_obligations": []} for key in packet["drafts"]]
            if kind == "review_requirement" and self.reject:
                functions[0].update(status="conditional", open_obligations=[
                    {"case": "default", "guarantee": "normal return", "missing": "the original assumption"}])
            if kind == "review_body" and ident == "entry" and self.close_obligation:
                functions[0].update(status="conditional", open_obligations=[
                    {"case": "default", "guarantee": "normal return", "missing": "the first requirement"}])
            checks = []
            for key, row in packet["audit_calls"].items():
                call = row["call"]
                check = {"call_id": key, "status": "unknown" if row["incomplete"] else "compatible",
                         "reason": "reviewed fixture call"}
                if (kind == "compare_call" and self.repair and call["caller"] == "entry"
                        and call["location"]["line"] == 2 and row["requirement"]["needed"] == self.conflicting_demand
                        and not any(case["ensure"] == "corrected return" for case in row["callee_cases"])):
                    target = call["callee"] if self.repair == "callee_draft" else ident
                    finding_source = packet["callee_context"][target] if target != ident else source
                    finding_evidence = [{key: finding_source[key] for key in ("path", "start", "end")}]
                    check.update(status="conflict", reason="the cited branch needs correction",
                                 finding={"kind": self.repair, "function_id": target, "cases": ["default"],
                                          "evidence": finding_evidence})
                if (kind == "review_body" and self.reject_body_call and "previous_drafts" in packet
                        and call["callee"] == "leaf_a"):
                    check.update(status="conflict", reason="the revised caller case cannot supply the resource")
                checks.append(check)
            return finish({"functions": functions, "call_checks": checks, "edge_reviews": []})
        return model

    def run_stage(self, **kwargs):
        return run(stage1_result=self.stage1, output=self.output, model_factory=self.factory,
                   contract_store_root=self.root / "contract_store", **kwargs)

    def test_fm_spec_info_and_short_verdicts_reach_checkpoint(self):
        self.function("entry", ["int entry(void) {", "    helper(1);", "    helper(0);",
                                "    return helper(2);", "}"])
        self.function("helper", ["int helper(int x) { return x ? 1 : -1; }"])
        self.edge("entry", "helper", 2, 3, 4)
        self.prepare()
        instructions = (Path(__file__).resolve().parents[1] / "stage2/AGENTS.md").read_text(encoding="utf-8")
        original = self.factory

        def factory(role, ident):
            if role == "edge":
                return original(role, ident)

            def model(messages, *, timeout):
                prompt = messages[0]["content"]
                self.assertIn(instructions, prompt)
                packet = json.loads(messages[1]["content"])
                task = packet["task"]
                if role == "write":
                    source = packet["source"][ident]
                    evidence = [{key: source[key] for key in ("path", "start", "end")}]
                    premise = "fixture environment" if ident == "entry" else "x must be nonzero"
                    return finish({"spec": {"signature": ident + "(void)", "pre_condition": premise,
                                            "post_condition": "returns one",
                                            "common_needs": [{"kind": "definition", "use": "result",
                                                              "need": "fixture definition", "evidence": evidence}]
                                            if ident == "entry" else []},
                                   "info": {"callees": [{"call_id": key, "pre_condition": "true",
                                                         "post_condition": "returns one"}
                                                        for key in task["outgoing"]]}})
                if task["kind"] == "compare_call":
                    self.assertIn("undetermined environmental or", prompt)
                    self.assertIn("concrete reachable call", prompt)
                    self.assertIn("success need not be guaranteed", prompt)
                    line = task["outgoing"][task["call_id"]]["location"]["line"]
                    if line == 2:
                        return finish({"verdict": "UNKNOWN", "reason": "environment premise is missing",
                                       "prior_call_dependencies": []})
                    if line == 3:
                        return finish({"verdict": "MISMATCH",
                                       "reason": "reachable helper(0) fails the stated nonzero precondition",
                                       "prior_call_dependencies": []})
                    return " " * 100_001
                self.assertIn("both success and failure when allowed", prompt)
                self.assertIn("both the function preconditions", prompt)
                return finish({"verdict": "MATCH", "reason": "returns one"})
            return model

        self.factory = factory
        state = self.run_stage()
        draft = state["function_records"]["entry"]["draft"]
        self.assertEqual(draft["cases"][0]["ensure"], "returns one")
        self.assertEqual({row["status"] for row in state["functions"].values()}, {"approved"})
        self.assertTrue(all("call_checks" not in row for row in state["functions"].values()))
        self.assertEqual(state["status"], "partial")
        checks = state["call_checks"]
        ids = {call["location"]["line"]: key for key, call in state["calls"].items()}
        self.assertEqual((checks[ids[2]]["status"], checks[ids[2]]["review_state"]), ("unknown", "reviewed"))
        self.assertEqual((checks[ids[3]]["status"], checks[ids[3]]["review_state"]), ("conflict", "reviewed"))
        self.assertEqual((checks[ids[4]]["status"], checks[ids[4]]["review_state"]), ("pending", "failed"))
        self.assertTrue(all(row["requirement"]["needed"] == "returns one"
                            for row in state["call_records"].values()))
        handoff = load_evidence(self.output / "stage2.json")
        need, = handoff.needs.values()
        self.assertEqual(need["status"], "approved")
        self.assertEqual(need["conflicting_call_ids"], [ids[3]])
        self.assertCountEqual(need["unverified_dependencies"], ids.values())
        self.assertEqual({row["call_id"]: [saved["check"] for saved in row["checks"]] for row in need["calls"]},
                         {key: [check] for key, check in checks.items()})
        self.assertEqual(self.run_stage(resume=True), state)

    def test_fm_call_review_tracks_actual_prior_use_across_revisions(self):
        self.function("entry", ["int entry(void) {", "    int resource = acquire();",
                                "    if (resource < 0) return -1;", "    try_log();",
                                "    return use(resource);", "}"])
        for name in ("acquire", "try_log", "use"):
            self.function(name, ["int " + name + "(void) { return 1; }"])
        for name, line in (("acquire", 2), ("try_log", 4), ("use", 5)):
            self.edge("entry", name, line)
        self.prepare()
        original = self.factory
        comparisons = []

        def factory(role, ident):
            fallback = original(role, ident)

            def model(messages, *, timeout):
                packet = json.loads(messages[1]["content"])
                task = packet["task"]
                if task["kind"] != "compare_call":
                    return fallback(messages, timeout)
                key = task["call_id"]
                audit = packet["audit_calls"][key]
                callee = audit["call"]["callee"]
                comparisons.append(callee)
                prior = [key for key in audit["prior_calls"]
                         if packet["prior_call_material"][key]["call"]["callee"] == "acquire"]
                if callee == "use":
                    self.assertEqual(len(prior), 1)
                    return finish({"verdict": "MATCH", "reason": "use consumes acquire's successful result",
                                   "prior_call_dependencies": prior})
                return finish({"verdict": "MATCH", "reason": "the ignored logging attempt may fail" if callee
                               == "try_log" else "caller returns on acquisition failure",
                               "prior_call_dependencies": []})
            return model

        self.factory = factory
        state = self.run_stage()
        ids = {call["callee"]: key for key, call in state["calls"].items()}
        self.assertEqual(state["call_checks"][ids["try_log"]]["prior_call_dependencies"], [])
        self.assertEqual(state["call_checks"][ids["use"]]["prior_call_dependencies"], [ids["acquire"]])
        self.assertEqual(state["status"], "completed")

        for callee, expected in (("try_log", {"try_log"}), ("acquire", {"acquire", "use"})):
            with self.subTest(callee=callee):
                state["function_records"][callee]["body_review"]["reason"] = "a revised provider review"
                (self.output / "stage2.json").write_text(json.dumps(state))
                comparisons.clear()
                state = self.run_stage(resume=True)
                self.assertEqual(set(comparisons), expected)
                self.assertEqual(state["call_checks"][ids["use"]]["status"], "compatible")

    def test_parallel_comparison_keeps_report_that_does_not_use_new_prior_check(self):
        self.set_up_calls()
        original = self.factory
        lines = []

        def factory(role, ident):
            fallback = original(role, ident)

            def model(messages, *, timeout):
                packet = json.loads(messages[1]["content"])
                task = packet["task"]
                if task["kind"] != "compare_call":
                    return fallback(messages, timeout)
                lines.append(task["outgoing"][task["call_id"]]["location"]["line"])
                return finish({"verdict": "MATCH", "reason": "the calls are independent",
                               "prior_call_dependencies": []})
            return model

        def batch(execute, state, scheduler, factory, guide, timeout, max_chars, save_progress):
            pending = list(state["run"]["pending"].values())
            if pending[0]["kind"] == "compare_call":
                pending.sort(key=lambda task: state["calls"][task["call_id"]]["location"]["line"])
            else:
                pending = pending[:1]
            return [(task, execute(task, state, scheduler, factory, guide, timeout, max_chars))
                    for task in pending]

        self.factory = factory
        state = self.run_stage(execute_batch=batch)
        self.assertEqual(lines, [2, 3])
        self.assertEqual(state["status"], "completed")

    def test_first_draft_deadline_survives_resume_and_other_functions_continue(self):
        import time
        from unittest.mock import patch
        self.set_up_calls()
        self.interrupt = ("generate", "entry")
        with self.assertRaises(KeyboardInterrupt):
            self.run_stage()
        path = self.output / "stage2.json"
        state = json.loads(path.read_text())
        budget = state["function_records"]["entry"]["first_draft_budget"]
        self.assertGreater(budget["spent_seconds"], 0)
        self.assertNotIn("started_at", budget)
        budget["spent_seconds"] = 899.8
        path.write_text(json.dumps(state))
        original = self.factory
        self.interrupt = None
        def factory(role, ident):
            if role == "write" and ident == "entry":
                def stall(messages, *, timeout):
                    self.assertLess(timeout, 0.21)
                    time.sleep(5)
                    self.fail("deadline did not interrupt the writer")
                return stall
            return original(role, ident)
        with patch.object(self, "factory", factory):
            final = self.run_stage(resume=True)
        self.assertIn("15 分钟", final["functions"]["entry"]["reason"])
        self.assertEqual(final["function_records"]["entry"]["first_draft_budget"]["spent_seconds"], 900)
        self.assertFalse(any(event[1:3] == ("review_body", "entry") for event in self.events))
        self.assertTrue(any(event[1:3] == ("review_body", "helper") for event in self.events))
        self.assertEqual(final, self.run_stage(resume=True))

    def test_saved_dispatch_already_expired_in_discovery(self):
        import time
        self.set_up_calls()
        self.interrupt = ("discover", "entry")
        with self.assertRaises(KeyboardInterrupt):
            self.run_stage()
        path = self.output / "stage2.json"
        state = json.loads(path.read_text())
        state["function_records"]["entry"]["first_draft_budget"]["started_at"] = time.time() - 901
        path.write_text(json.dumps(state))
        self.interrupt = None
        self.events.clear()
        final = self.run_stage(resume=True)
        self.assertIn("首次补边", final["functions"]["entry"]["reason"])
        self.assertFalse(any(event[2] == "entry" for event in self.events))

    def call_keys(self, state):
        return [key for key, row in sorted(state["calls"].items(), key=lambda item: item[1]["location"]["line"])]

    def test_selected_requirement_rechecked_with_original_caller_and_stage_three_reads_handoff(self):
        self.set_up_calls()
        state = self.run_stage()
        changed, untouched = self.call_keys(state)
        records = state["call_records"]
        self.assertEqual(state["checkpoint_version"], 3)
        self.assertEqual(state["status"], "completed")
        self.assertEqual([entry[:3] for entry in self.events if entry[0] == "edge"],
                         [("edge", "discover", "entry"), ("edge", "discover", "helper")])
        self.assertEqual(len(records[changed]["requirement_versions"]), 2)
        self.assertEqual(len(records[untouched]["requirement_versions"]), 1)
        for event in (row for row in self.events if row[1] in ("revise_requirement", "review_requirement")):
            self.assertEqual(list(event[4]["audit_calls"]), [changed])
            self.assertEqual(event[4]["previous_drafts"]["entry"]["cases"][0]["ensure"], "normal return")
        evidence = load_evidence(self.output / "stage2.json")
        self.assertEqual(evidence.stage2["calls"][changed]["caller"], "entry")
        self.assertEqual(state["functions"]["entry"]["draft"]["common_needs"][0]["kind"], "definition")

    def test_entry_demand_is_handed_down_before_matching(self):
        self.set_up_calls()
        spec = self.root / "requirements.txt"
        spec.write_text("Entry must return a usable result.")
        first = self.run_stage(top_level_spec=[spec], stop_after_functions=1)
        writer = next(e[4] for e in self.events if e[1] == "generate")
        review = next(e[4] for e in self.events if e[1] == "review_body")
        self.assertEqual(next(iter(writer["top_level_requirements"].values()))["text"], spec.read_text())
        self.assertEqual(writer["audit_calls"], {})
        self.assertEqual(review["audit_calls"], {})
        self.assertEqual(len(review["drafts"]["entry"]["call_requirements"]), 2)
        self.assertEqual(first["functions"]["entry"]["body_review"]["status"], "approved")
        self.assertTrue(all(c["review_state"] == "unreviewed" for c in first["call_checks"].values()))
        self.assertTrue(all(c["status"] == "pending" for c in first["call_checks"].values()))
        self.events.clear()
        self.run_stage(top_level_spec=[spec], resume=True)
        child = next(e[4] for e in self.events if e[1:3] == ("generate", "helper"))
        self.assertEqual(len(child["task"]["upstream"]["entry"]["call_requirements"]), 2)
        kinds = [e[1] for e in self.events]
        self.assertLess(kinds.index("review_body"), kinds.index("compare_call"))

    def test_candidate_survives_interruption_and_old_guarantee_rejection(self):
        self.set_up_calls()
        self.interrupt = ("review_requirement", "entry")
        with self.assertRaises(KeyboardInterrupt):
            self.run_stage()
        checkpoint = json.loads((self.output / "stage2.json").read_text())
        changed, untouched = self.call_keys(checkpoint)
        self.assertEqual(checkpoint["call_records"][changed]["requirement"]["needed"], "original demand")
        self.assertEqual(checkpoint["function_records"]["entry"]["candidate"]["call_id"], changed)
        self.assertIn(untouched, checkpoint["calls"])
        self.assertEqual(len(checkpoint["run"]["discovery"]), 2)

        self.interrupt = None
        self.reject = True
        self.events.clear()
        state = self.run_stage(resume=True)
        self.assertEqual(state["status"], "partial")
        self.assertEqual(state["call_records"][changed]["requirement"]["needed"], "original demand")
        self.assertEqual(state["call_records"][changed]["repair_issue"]["body_review"]["status"], "conditional")
        self.assertNotIn("candidate", state["function_records"]["entry"])
        self.assertFalse(any(role == "edge" for role, *_ in self.events))
        self.assertEqual(self.run_stage(resume=True), state)

    def test_joint_requirement_review_updates_the_authoritative_body_obligations(self):
        self.set_up_calls()
        self.close_obligation = True
        state = self.run_stage()
        record = state["function_records"]["entry"]
        self.assertEqual(len(record["body_versions"]), 1)
        self.assertEqual(record["body_review"]["status"], "approved")
        self.assertEqual(record["body_review"]["open_obligations"], [])
        self.assertEqual(state["functions"]["entry"]["body_review"], record["body_review"])

    def test_unadmitted_function_limit_allows_repair_on_resume(self):
        self.set_up_calls()
        first = self.run_stage(stop_after_functions=1)
        self.assertEqual(first["run"]["stop_reason"], "function_limit")
        self.assertEqual(set(first["functions"]), {"entry"})
        self.events.clear()
        final = self.run_stage(stop_after_functions=2, resume=True)
        self.assertEqual(final["status"], "completed")
        self.assertEqual({ident for role, _, ident, *_ in self.events if role == "edge"}, {"helper"})
        self.assertIn(("review", "review_requirement", "entry"), [row[:3] for row in self.events])

    def test_callee_revision_refreshes_both_incoming_sites(self):
        self.set_up_calls()
        self.repair = "callee_draft"
        state = self.run_stage()
        self.assertEqual(state["status"], "completed")
        self.assertEqual(state["functions"]["helper"]["draft"]["cases"][0]["ensure"], "corrected return")
        self.assertEqual(len(state["function_records"]["helper"]["body_versions"]), 2)
        compare = [event[3] for event in self.events if event[1] == "compare_call"]
        for key in state["calls"]:
            self.assertEqual(compare.count(key), 2)
        self.assertEqual(state["functions"]["entry"]["draft"]["cases"][0]["ensure"], "normal return")

    def test_body_change_audits_all_outgoing_calls_but_refreshes_only_changed_requirement(self):
        self.set_up_propagation()
        self.repair = None
        initial = self.run_stage()
        state_path = self.output / "stage2.json"
        initial["function_records"]["helper"]["body_review"]["reason"] = "published additional source finding"
        state_path.write_text(json.dumps(initial))
        self.events.clear()
        self.repair = "callee_draft"
        self.edit_body_call = True
        self.interrupt = ("compare_call", "helper")
        self.interrupt_requirement = "corrected first exit"
        with self.assertRaises(KeyboardInterrupt):
            self.run_stage(resume=True)
        checkpoint = json.loads(state_path.read_text())
        changed, = (key for key, call in checkpoint["calls"].items() if call["callee"] == "leaf_a")
        self.assertTrue(checkpoint["call_records"][changed]["refresh_after_body_change"])
        self.assertEqual(checkpoint["call_checks"][changed]["status"], "pending")
        self.assertEqual(checkpoint["call_checks"][changed]["review_state"], "stale")
        self.assertEqual(checkpoint["functions"]["helper"]["status"], "approved")
        self.interrupt = None
        state = self.run_stage(resume=True)
        self.assertEqual(state["status"], "completed")
        revision, = [event for event in self.events if event[1] == "revise_body"]
        start = self.events.index(revision)
        body_review = self.events[start + 1]
        self.assertEqual(body_review[:3], ("review", "review_body", "helper"))
        outgoing = {row["callee"]: key for key, row in state["calls"].items() if row["caller"] == "helper"}
        self.assertEqual(set(body_review[4]["audit_calls"]), set(outgoing.values()))
        compared = {event[3] for event in self.events[start + 2:] if event[1] == "compare_call"}
        self.assertIn(outgoing["leaf_a"], compared)
        self.assertNotIn(outgoing["leaf_b"], compared)
        untouched = outgoing["leaf_b"]
        self.assertEqual(state["call_records"][untouched]["requirement"],
                         initial["call_records"][untouched]["requirement"])

    def test_body_revision_with_new_conflict_on_unchanged_requirement_keeps_effective_body(self):
        self.set_up_propagation()
        self.repair = None
        initial = self.run_stage()
        state_path = self.output / "stage2.json"
        initial["function_records"]["helper"]["body_review"]["reason"] = "published additional source finding"
        state_path.write_text(json.dumps(initial))
        self.repair = "callee_draft"
        self.reject_body_call = True

        state = self.run_stage(resume=True)
        row = state["function_records"]["helper"]
        leaf, = (key for key, call in state["calls"].items() if call["callee"] == "leaf_a")
        self.assertEqual(row["draft"]["cases"][0]["ensure"], "normal return")
        self.assertEqual(row["repair_issue"]["new_call_conflicts"], [leaf])
        self.assertEqual(state["call_checks"][leaf]["status"], "compatible")
        self.assertEqual(state["status"], "partial")

    def test_discovery_gap_preserves_body_approval_and_links_stage_three_evidence(self):
        self.function("entry", ["int entry(void) {", "    return callback();", "}"])
        self.function("helper", ["int helper(void) { return __builtin_constant_p(1); }"])
        ids, units = {}, []
        for name, value in (("entry", {"gap": "runtime_call_result"}), ("helper", {"function": "builtin"})):
            node = self.graph["nodes"].pop(name)
            node["linkage"] = "external"
            ident = function_id("target", node["source"], name, node["type"])
            ids[name] = ident
            self.graph["nodes"][ident] = {**node, "id": ident}
            path = str(self.source / node["source"]["path"])
            loc = {"path": path, "line": 1, "column": 1}
            units.append({
                "source": path,
                "declarations": {
                    "caller": {**node, "location": loc, "definition": True},
                    "builtin": {"name": "__builtin_constant_p", "type": "int (int)", "compiler_builtin": True},
                },
                "calls": [{"caller": "caller", "callee": None, "site_id": name + "-site", "value": value,
                           "location": {**loc, "line": 2 if name == "entry" else 1}}],
                "value_flow": {"slots": {}, "writes": []},
            })
        self.common_need_owner = ids["entry"]
        self.prepare(tuple(ids.values()), units=units)
        state = self.run_stage()

        entry, helper = ids["entry"], ids["helper"]
        gap, = state["analysis_gaps"]
        self.assertEqual(gap["caller"], entry)
        self.assertEqual(gap["site_id"], "entry-site")
        self.assertEqual(gap["kind"], "runtime_source")
        self.assertEqual(state["functions"][entry]["body_review"]["status"], "approved")
        self.assertEqual(state["functions"][entry]["status"], "approved")
        self.assertEqual(state["functions"][entry]["unverified_dependencies"], [gap["gap_id"]])
        self.assertEqual(state["run"]["discovery"][helper]["gaps"][0]["kind"], "compiler_builtin")
        self.assertEqual(state["functions"][helper]["status"], "approved")
        self.assertEqual(state["functions"][helper]["unverified_dependencies"], [])
        self.assertEqual(state["status"], "partial")
        handoff = load_evidence(self.output / "stage2.json")
        need, = handoff.needs.values()
        self.assertIn(gap["gap_id"], need["unverified_dependencies"])
        packet = handoff.for_need(need["id"])
        self.assertEqual(packet["analysis_gaps"], [gap])
        self.assertEqual(packet["function_coverage"], state["functions"][entry]["function_coverage"])
        ref, = gap["evidence"]
        self.assertTrue(any(row["path"] == ref["path"] and row["start_line"] == ref["start"]
                            and row["end_line"] == ref["end"] for row in packet["sources"]))
        self.assertEqual(self.run_stage(resume=True), state)

    def test_overlay_only_closes_stage_one_gap_when_no_unresolved_path_remains(self):
        self.set_up_calls()
        site = self.graph["edges"].pop("entry-helper")["callsites"][0]
        self.graph["analysis_gaps"] = [{"caller": "entry", "location": site, "reason": "unresolved_call"}]
        self.prepare()
        stage1 = json.loads(self.stage1.read_text())
        materials = Materials(self.stage1, stage1, [], None, self.output)
        overlay = {"proposal": {"caller": "entry", "callee": "helper", "site_id": site["site_id"],
                                "path": materials.alias("target", site["path"]),
                                "line": site["line"], "column": site["column"], "binding_kind": "indirect_bound"}}
        for kind, expected in (("runtime_source", {"internal", "unresolved"}), ("reuse_boundary", {"internal"})):
            with self.subTest(kind=kind):
                discovery = {"entry": {"gaps": [{"site_id": site["site_id"], "kind": kind}],
                    "sites": {site["site_id"]: {"status": "complete" if kind == "reuse_boundary" else "partial",
                        "location": {"path": materials.alias("target", site["path"]), "line": site["line"], "column": site["column"]}}}}}
                calls = plan(stage1, overlay, materials, discovery)[2]
                self.assertEqual({call["kind"] for call in calls.values()}, expected)

    def test_resume_rejects_relocated_top_level_requirements_and_preserves_checkpoint(self):
        self.function("entry", ["int entry(void) { return 0; }"])
        self.prepare()
        original = self.root / "original" / "requirements.txt"
        relocated = self.root / "relocated" / original.name
        for path in (original, relocated):
            path.parent.mkdir()
            path.write_text("Entry returns zero.\n")
        self.run_stage(top_level_spec=[original])
        path = self.output / "stage2.json"
        initial = path.read_bytes()

        with self.assertRaisesRegex(ValueError, "use a new run directory"):
            self.run_stage(resume=True, top_level_spec=[relocated])
        self.assertEqual(path.read_bytes(), initial)

    def test_resume_pins_compact_index_and_ignores_unused_raw_graph(self):
        self.function("entry", ["int entry(void) { return 0; }"])
        self.prepare()
        stage1 = json.loads(self.stage1.read_text())
        raw = self.stage1.parent / stage1["provenance"]["raw_graph"]
        compact = self.stage1.parent / "value-flow.jsonl"
        units = json.loads(raw.read_text())["units"]
        header = {"schema_version": 1, "project": str(self.source.parent)}
        compact.write_text("\n".join(json.dumps(row) for row in [header, *units]) + "\n")
        stage1["provenance"].update(value_flow_index=compact.name, value_flow_index_sha256=sha256(compact))
        self.stage1.write_text(json.dumps(stage1))
        state = self.run_stage()
        self.assertEqual(state["status"], "completed")
        self.assertEqual(state["identity"]["graph_index_sha256"], sha256(compact))

        raw.write_text("{}")
        self.assertEqual(self.run_stage(resume=True), state)
        path = self.output / "stage2.json"
        initial = path.read_bytes()
        compact.write_text("{}\n")
        with self.assertRaisesRegex(ValueError, "use a new run directory"):
            self.run_stage(resume=True)
        self.assertEqual(path.read_bytes(), initial)

    def test_report_from_a_settled_task_cannot_overwrite_current_state(self):
        self.set_up_calls()
        state = self.run_stage()
        stage1 = json.loads(self.stage1.read_text())
        materials = Materials(self.stage1, stage1, [], None, self.output)
        materials.contract_log = ContractLog(self.output, ContractStore(self.root / "contract_store"))
        model = IncrementalSchedule(stage1, materials, audit_calls, max_revisions=1, stop_after_functions=None)
        task, = (row["task"] for row in state["run"]["settled"].values()
                 if row["task"]["kind"] == "review_requirement")
        self.assertIs(model.commit_result(state, task, {"error": "late response"}), state)

    def test_requirement_oscillation_preserves_current_version_and_settles(self):
        self.set_up_calls()
        initial = self.run_stage(max_revisions=2)
        state_path = self.output / "stage2.json"
        initial["function_records"]["helper"]["body_review"]["reason"] = "published additional source finding"
        state_path.write_text(json.dumps(initial))
        self.conflicting_demand = "fixed demand"
        self.revised_demand = "original demand"
        self.events.clear()

        state = self.run_stage(max_revisions=2, resume=True)
        changed, _ = self.call_keys(state)
        record = state["call_records"][changed]
        self.assertEqual(record["requirement"]["needed"], "fixed demand")
        self.assertEqual(len(record["requirement_versions"]), 2)
        self.assertIn("repeats an effective", record["repair_issue"]["reason"])
        self.assertFalse(any(event[1] == "review_requirement" for event in self.events))
        self.assertEqual(state["run"]["pending"], {})
        self.assertEqual(state["status"], "partial")

    def test_revision_limit_exposes_the_targeted_unsolved_finding(self):
        self.set_up_calls()
        state = self.run_stage(max_revisions=0)
        changed, _ = self.call_keys(state)
        reason = state["function_records"]["entry"]["repair_limits"][changed]
        self.assertEqual(reason["finding"]["kind"], "caller_requirement")
        self.assertEqual(state["status"], "partial")
        self.assertEqual(state["run"]["pending"], {})

    def test_implementation_conflict_stays_visible(self):
        self.set_up_calls()
        self.repair = "implementation_conflict"
        state = self.run_stage()
        changed, _ = self.call_keys(state)
        self.assertEqual(state["status"], "partial")
        self.assertEqual(state["call_records"][changed]["check"]["finding"]["kind"], self.repair)
        self.assertFalse(any(kind.startswith("revise_") for _, kind, *_ in self.events))


if __name__ == "__main__":
    unittest.main()
