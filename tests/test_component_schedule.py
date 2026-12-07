"""Component scheduling acceptance on A -> {B,C} -> D."""
from copy import deepcopy
from types import SimpleNamespace
import json
import unittest
from unittest.mock import patch

from stage2.inputs import digest
from stage2_component.schedule import Scheduler, draft_version, run_forward


def fixture():
    groups = {"A": ["a"], "B": ["b1", "b2"], "C": ["c"], "D": ["d"]}
    calls = {key: {"caller": source, "callee": target} for key, source, target in
             [("ab", "a", "b1"), ("ac", "a", "c"), ("bb", "b1", "b2"),
              ("bb2", "b2", "b1"), ("bd", "b2", "d"), ("cd", "c", "d")]}
    graph = SimpleNamespace(groups=groups, calls=calls, nodes={},
                            parents={"A": set(), "B": {"A"}, "C": {"A"}, "D": {"B", "C"}},
                            outgoing={ident: {key: row for key, row in calls.items() if row["caller"] == ident}
                                      for members in groups.values() for ident in members})
    state = {"components": {cid: {"members": list(members)} for cid, members in groups.items()},
             "run": {"phase": "writing"}}
    return state, graph


def terms(value="enough"):
    return {"condition": "normal", "available": value, "needed": "valid"}


class ComponentScheduleTests(unittest.TestCase):
    def run_model(self, state, graph, model, checkpoints=None, max_revisions=2):
        materials = SimpleNamespace(stage1={"provenance": {}}, compile_args={}, alias=lambda *args: args[-1])
        store = SimpleNamespace(collect=lambda *args, **kwargs: {})
        with patch("stage2_component.schedule.roles.execute", side_effect=model):
            run_forward(state, graph, materials, store, None, timeout=10,
                        first_draft_seconds=10, max_revisions=max_revisions,
                        checkpoint=lambda: checkpoints.append(deepcopy(state)) if checkpoints is not None else None)

    def writer(self, task, graph, records, *_args, **_kwargs):
        cid = task["component_id"]
        supplies = [{"call_id": key, **terms()} for key, call in graph.calls.items()
                    if call["caller"] in task["members"]]
        return {"value": {"component_id": cid, "tag": task["tag"],
                          "specs": {ident: {"body": ident} for ident in task["members"]},
                          "supplies": supplies}, "material_references": [{"path": "source", "start": 1, "end": 2}],
                "material_packet": {"source": "fixed"}, "compilation_contexts": []}

    def test_one_component_draft_review_revision_and_conditional_successors(self):
        state, graph = fixture()
        seen, checkpoints = [], []
        def model(task, *args, **kwargs):
            seen.append((task["component_id"], task["kind"], task["tag"], task["members"]))
            if task["kind"] == "write":
                return self.writer(task, *args, **kwargs)
            cid = task["component_id"]
            self.assertEqual(state["components"][cid]["material_packet"], {"source": "fixed"})
            status = "revise" if cid == "B" and task["tag"] == "initial" else "conditional" if cid == "C" else "approved"
            return {"value": {"component_id": cid, "tag": task["tag"], "status": status, "reason": "reason"}}
        self.run_model(state, graph, model, checkpoints)
        self.assertEqual(state["run"]["phase"], "reflecting")
        self.assertEqual(state["components"]["C"]["status"], "conditional")
        self.assertEqual(state["components"]["D"]["status"], "approved")
        self.assertEqual([row[:3] for row in seen if row[0] == "B"],
                         [("B", "write", "initial"), ("B", "review", "initial"),
                          ("B", "write", "own_spec"), ("B", "review", "own_spec")])
        self.assertTrue(all(row[3] == ["b1", "b2"] for row in seen if row[0] == "B"))
        self.assertTrue(any(snapshot["run"].get("current_step", {}).get("component_id") == "B"
                            and snapshot["components"]["B"].get("status") == "review_ready" for snapshot in checkpoints))
        self.assertNotIn("stacks", state["run"])

    def test_review_failure_resumes_staged_draft_without_rewriting(self):
        state, graph = fixture()
        seen = []
        def failing(task, *args, **kwargs):
            seen.append(task["kind"])
            if task["kind"] == "write":
                return self.writer(task, *args, **kwargs)
            raise RuntimeError("review interrupted")
        self.run_model(state, graph, failing)
        self.assertEqual(state["run"]["phase"], "paused")
        self.assertEqual(state["run"]["group_tasks"][0]["step"], "review")
        def resumed(task, *args, **kwargs):
            if task["component_id"] == "A":
                self.assertEqual(task["kind"], "review")
            if task["kind"] == "write":
                return self.writer(task, *args, **kwargs)
            return {"value": {"component_id": task["component_id"], "tag": task["tag"], "status": "approved"}}
        self.run_model(state, graph, resumed)
        self.assertEqual(state["run"]["phase"], "reflecting")

    def test_question_returns_with_answer_then_upstream_change(self):
        state, graph = fixture()
        seen = []
        def model(task, *args, **kwargs):
            seen.append((task["component_id"], task["kind"], task["tag"]))
            if task["kind"] == "write":
                value = self.writer(task, *args, **kwargs)
                if task["tag"] == "callee_question":
                    value["value"]["answers"] = {task["feedback"][0]["feedback_id"]: "source proves capacity"}
                return value
            value = {"component_id": task["component_id"], "tag": task["tag"], "status": "approved"}
            if task["component_id"] == "B" and task["tag"] == "initial":
                value.update(status="conditional", reason="need caller capacity", feedback=[
                    {"kind": "upstream", "target_component_id": "A", "call_ids": ["ab"]}])
            return {"value": value}
        self.run_model(state, graph, model)
        self.assertIn(("A", "write", "callee_question"), seen)
        self.assertIn(("B", "write", "upstream_change"), seen)
        self.assertEqual(state["run"]["feedback"][0]["status"], "returned")
        self.assertEqual(state["run"]["feedback"][0]["supply_changes"], {})
        self.assertEqual(state["components"]["B"]["status"], "approved")

    def settled(self):
        state, graph = fixture()
        scheduler = Scheduler(state, graph, 1)
        for cid, row in state["components"].items():
            row.update(specs={ident: "body" for ident in row["members"]},
                       supplies=[{"call_ids": [key], **terms()} for key, call in graph.calls.items()
                                 if call["caller"] in row["members"]],
                       status="approved", initial_settled=True, write_finished=True)
            scheduler.publish(cid)
        for cid, row in state["components"].items():
            row["review_incoming_versions"] = scheduler.incoming(cid)[1]
        return state, graph, scheduler

    def test_only_actual_changed_cross_group_supply_notifies(self):
        state, graph, scheduler = self.settled()
        row = state["components"]["A"]
        row["supplies"][0]["available"] = "larger"
        task = scheduler.new("A", "callee_question")
        scheduler.finish(task, "approved")
        self.assertIsNotNone(scheduler.active("B"))
        self.assertIsNone(scheduler.active("C"))
        # Internal B edges are never cross-group scheduling destinations.
        task = scheduler.active("B")
        task["step"] = "done"
        state["components"]["B"]["supplies"][0]["available"] = "internal update"
        task = scheduler.new("B", "own_spec")
        scheduler.finish(task, "approved")
        self.assertIsNone(scheduler.active("B"))

    def test_stale_review_cannot_publish(self):
        state, graph, scheduler = self.settled()
        task = scheduler.new("B", "upstream_change")
        task["incoming_versions"] = scheduler.incoming("B")[1]
        task["step"] = "review"
        task["staged"] = {"draft_version": draft_version(state["components"]["B"]), "material_references": []}
        submitted = scheduler.task_input(task)
        state["components"]["A"]["published_supplies"]["ab"] = digest("new terms")
        scheduler.review(task, {"value": {"status": "approved"}}, submitted)
        self.assertEqual(task["step"], "write")
        self.assertEqual(task["tag"], "upstream_change")
        self.assertTrue(state["components"]["B"]["reviews"][-1]["stale"])

    def test_intra_group_and_ordinary_conditional_do_not_dispatch(self):
        state, graph, scheduler = self.settled()
        task = scheduler.new("B", "initial")
        task["incoming_versions"] = scheduler.incoming("B")[1]
        self.assertFalse(scheduler.questions(task, {"status": "conditional", "questions": [
            {"kind": "upstream", "target_component_id": "B", "call_ids": ["bb"]},
            {"target_component_id": "A", "call_ids": ["ab"]}]}))
        self.assertEqual(scheduler.feedback, [])

    def test_repeated_revise_is_bounded(self):
        state, graph = fixture()
        def model(task, *args, **kwargs):
            if task["kind"] == "write":
                return self.writer(task, *args, **kwargs)
            return {"value": {"component_id": task["component_id"], "tag": task["tag"],
                              "status": "revise", "reason": "still unresolved"}}
        self.run_model(state, graph, model, max_revisions=1)
        self.assertEqual(state["run"]["phase"], "paused")
        self.assertTrue(all(task["attempts"]["own_spec"] == 1 for task in state["run"]["group_tasks"]))
        self.assertEqual(state["components"]["A"]["status"], "incomplete")
        self.assertEqual(state["components"]["A"]["review"]["status"], "revise")
        self.assertNotIn("specs", state["components"]["B"])
        def repaired(task, *args, **kwargs):
            if task["kind"] == "write":
                return self.writer(task, *args, **kwargs)
            return {"value": {"component_id": task["component_id"], "tag": task["tag"], "status": "approved"}}
        self.run_model(state, graph, repaired, max_revisions=1)
        self.assertEqual(state["run"]["phase"], "reflecting")

    def test_distinct_feedback_chains_do_not_share_revision_allowance(self):
        state, graph, scheduler = self.settled()
        first = scheduler.new("B", "upstream_change")
        first["attempts"]["upstream_change"] = 1
        scheduler.finish(first, "approved")
        second = scheduler.new("B", "upstream_change")
        self.assertEqual(second["attempts"], {})

    def test_incomplete_group_does_not_stop_unrelated_branch(self):
        state, graph = fixture()
        def model(task, *args, **kwargs):
            if task["kind"] == "write":
                return self.writer(task, *args, **kwargs)
            return {"value": {"component_id": task["component_id"], "tag": task["tag"],
                              "status": "revise" if task["component_id"] == "B" else "approved",
                              "reason": "counterexample"}}
        self.run_model(state, graph, model, max_revisions=0)
        self.assertEqual(state["run"]["phase"], "paused")
        self.assertEqual(state["components"]["B"]["status"], "incomplete")
        self.assertEqual(state["components"]["C"]["status"], "approved")
        self.assertNotIn("specs", state["components"]["D"])

    def test_pooled_first_draft_budget_and_event_summary(self):
        state, graph = fixture()
        allowances = {}
        def model(task, *args, **kwargs):
            allowances[(task["component_id"], task["kind"])] = kwargs["timeout"]
            if task["kind"] == "write":
                result = self.writer(task, *args, **kwargs)
            else:
                result = {"value": {"component_id": task["component_id"], "tag": task["tag"], "status": "approved"}}
            result["telemetry"] = {"rounds": 2, "reads": 1}
            return result
        materials = SimpleNamespace(stage1={"provenance": {}}, compile_args={}, alias=lambda *args: args[-1])
        store = SimpleNamespace(collect=lambda *args, **kwargs: {})
        with patch("stage2_component.schedule.roles.execute", side_effect=model):
            run_forward(state, graph, materials, store, None, timeout=100, first_draft_seconds=5,
                        max_revisions=1, checkpoint=lambda: None)
        self.assertEqual(allowances[("A", "write")], 5)
        self.assertEqual(allowances[("B", "write")], 10)
        self.assertEqual(state["run"]["events"][0]["rounds"], 2)
        self.assertTrue(all("staged" not in task for task in state["run"]["group_tasks"]))

    def test_exhausted_first_draft_pauses_without_conditional_contract(self):
        state, graph = fixture()
        state["components"]["A"]["first_draft_elapsed"] = 10
        self.run_model(state, graph, lambda *args, **kwargs: self.fail("expired work must not run"))
        self.assertEqual(state["run"]["phase"], "paused")
        self.assertEqual(state["run"]["stop_reason"], "first_draft_budget")
        self.assertEqual(state["components"]["A"]["status"], "pending")
        self.assertNotIn("review", state["components"]["A"])
        def resumed(task, *args, **kwargs):
            if task["kind"] == "write":
                return self.writer(task, *args, **kwargs)
            return {"value": {"component_id": task["component_id"], "tag": task["tag"], "status": "approved"}}
        self.run_model(state, graph, resumed)
        self.assertEqual(state["run"]["phase"], "reflecting")

    def test_real_role_protocol_runs_draft_review_and_partial_revision(self):
        from tests import test_stage2_roles as fixtures
        source = fixtures.RoleTests()
        source.setUp()
        self.addCleanup(source.doCleanups)
        source.materials.stage1.setdefault("provenance", {})
        graph = source.graph
        graph.groups = {"ab": ["a", "b"], "c": ["c"]}
        graph.parents = {"ab": set(), "c": {"ab"}}
        graph.coverage_gaps = []
        graph.calls = {key: call for rows in graph.outgoing.values() for key, call in rows.items()}
        state = {"components": {cid: {"members": members} for cid, members in graph.groups.items()},
                 "run": {"phase": "writing"}}
        def factory(role, cid):
            def model(messages, *, timeout):
                packet = json.loads(messages[1]["content"])
                task = packet["task"]
                report = {"component_id": cid, "tag": task["tag"]}
                if role == "write":
                    report["specs"] = {ident: fixtures.BODY for ident in graph.groups[cid]}
                    if task["tag"] == "initial":
                        report["supplies"] = [{"call_id": key, **fixtures.TERMS} for key in packet["required_call_ids"]]
                elif cid == "ab" and task["tag"] == "initial":
                    report.update(status="revise", reason="correct failure case", feedback=[
                        {"kind": "own_spec", "target_component_id": cid, "call_ids": []}])
                else:
                    report["status"] = "approved"
                return json.dumps({"tool": "finish", "report": report})
            return model
        store = SimpleNamespace(collect=lambda *args, **kwargs: fixtures.BUILTIN)
        run_forward(state, graph, source.materials, store, factory, timeout=10,
                    first_draft_seconds=5, max_revisions=1, checkpoint=lambda: None)
        self.assertEqual(state["run"]["phase"], "reflecting", state["run"])
        self.assertEqual(state["components"]["ab"]["status"], "approved")
        self.assertTrue(all("call_id" in row for row in state["components"]["ab"]["supplies"]))


if __name__ == "__main__":
    unittest.main()
