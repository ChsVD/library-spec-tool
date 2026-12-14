"""Component scheduling acceptance on A -> {B,C} -> D."""
from copy import deepcopy
from types import SimpleNamespace
import json
import unittest
from unittest.mock import patch

from stage2.inputs import digest
from stage2_component.history import history_context, read_history, save_snapshot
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

    def mixed_revision(self):
        return {"component_id": "B", "status": "revise", "reason": "missing capacity proof and wrong return clause",
                "issues": [{"kind": "proof_gap", "requirement": "capacity", "call_ids": ["ab"], "reason": "unproved"},
                           {"kind": "spec_error", "requirement": "return behavior", "call_ids": [], "reason": "wrong clause"}],
                "feedback": [{"kind": "upstream", "target_component_id": "A", "call_ids": ["ab"], "issue_index": 0},
                             {"kind": "own_spec", "target_component_id": "B", "call_ids": [], "issue_index": 1}]}

    def test_mixed_review_keeps_local_fix_with_or_without_upstream_answer(self):
        for useful in (False, True):
            with self.subTest(useful=useful):
                state, graph = fixture()
                resumed = []
                def model(task, *args, **kwargs):
                    cid, tag = task["component_id"], task["tag"]
                    if task["kind"] == "write":
                        result = self.writer(task, *args, **kwargs)
                        if useful and (cid, tag) == ("A", "callee_question"):
                            question = task["feedback"][0]["feedback_id"]
                            result["value"]["answers"] = {question: "caller contains a capacity check"}
                        if cid == "B" and tag != "initial":
                            pending = task["pending_local_revision"]
                            row = state["components"]["B"]
                            local_id, = pending["issue_ids"]
                            self.assertEqual(row["issues"][local_id]["kind"], "spec_error")
                            self.assertEqual(pending["review_id"], row["reviews"][0]["task_id"])
                            self.assertEqual(pending["snapshot_id"], row["reviews"][0]["snapshot_id"])
                            self.assertEqual(len(pending["feedback"]), 1)
                            resumed.append(tag)
                            result["value"]["specs"]["b1"]["body"] = "corrected return clause"
                        return result
                    if (cid, tag) == ("B", "initial"):
                        return {"value": {**self.mixed_revision(), "tag": tag}}
                    report = {"component_id": cid, "tag": tag, "status": "approved"}
                    if cid == "B":
                        self.assertIsNotNone(task["pending_local_revision"])
                        report.update(status="conditional", reason="capacity still requires proof", issue_updates=[
                            {"issue_id": ident, "status": "resolved" if issue["kind"] == "spec_error" else "open",
                             "reason": "checked current candidate"} for ident, issue in state["components"]["B"]["issues"].items()])
                        if not useful:
                            gap_id, = (ident for ident, issue in state["components"]["B"]["issues"].items()
                                       if issue["kind"] == "proof_gap")
                            report.update(status="revise", feedback=[{"kind": "upstream", "target_component_id": "A",
                                                                     "call_ids": ["ab"], "issue_id": gap_id}])
                    return {"value": report}

                self.run_model(state, graph, model)
                row = state["components"]["B"]
                self.assertEqual(resumed, ["upstream_change" if useful else "own_spec"])
                self.assertEqual(row["specs"]["b1"]["body"], "corrected return clause")
                self.assertEqual(row["status"], "conditional")
                self.assertEqual({issue["kind"]: issue["status"] for issue in row["issues"].values()},
                                 {"spec_error": "resolved", "proof_gap": "open"})
                updated = next(task for task in state["run"]["group_tasks"] if task["component_id"] == "B")
                self.assertNotIn("pending_local_revision", updated)

    def test_partial_spec_revision_preserves_answer_through_current_review(self):
        state, graph = fixture()
        answer = "caller establishes capacity before the call"
        def model(task, *args, **kwargs):
            cid, tag = task["component_id"], task["tag"]
            report = {"component_id": cid, "tag": tag, "status": "approved"}
            if task["kind"] == "write":
                result = self.writer(task, *args, **kwargs)
                if (cid, tag) == ("A", "callee_question"):
                    result["value"]["answers"] = {task["feedback"][0]["feedback_id"]: answer}
                if (cid, tag) == ("A", "own_spec"):
                    self.assertEqual(list(task["active_answers"].values()), [answer])
                    result["value"]["specs"] = {"a": {"body": "corrected an unrelated result clause"}}
                return result
            if (cid, tag) == ("B", "initial"):
                report.update(status="conditional", reason="need caller capacity", issues=[
                    {"kind": "proof_gap", "requirement": "capacity", "call_ids": ["ab"], "reason": "missing proof"}],
                    feedback=[{"kind": "upstream", "target_component_id": "A", "call_ids": ["ab"], "issue_index": 0}])
            if (cid, tag) == ("A", "callee_question"):
                report.update(status="revise", reason="incorrect result clause", issues=[
                    {"kind": "spec_error", "requirement": "error propagation", "call_ids": [], "reason": "incorrect clause"}])
            if (cid, tag) == ("A", "own_spec"):
                row = state["components"]["A"]
                self.assertEqual(list(task["active_answers"].values()), [answer])
                self.assertEqual(history_context(row)["current_snapshot"]["writer"]["answers"], task["active_answers"])
                issue_id, = row["issues"]
                report["issue_updates"] = [{"issue_id": issue_id, "status": "resolved", "reason": "corrected clause"}]
            if (cid, tag) == ("B", "upstream_change"):
                issue_id, = state["components"]["B"]["issues"]
                report["issue_updates"] = [{"issue_id": issue_id, "status": "resolved", "reason": "capacity verified"}]
            return {"value": report}

        self.run_model(state, graph, model)
        link, = state["run"]["feedback"]
        row = state["components"]["A"]
        self.assertEqual(link["answer"], answer)
        self.assertEqual(link["answer_snapshot_id"], row["current_snapshot_id"])
        self.assertEqual(row["snapshots"][link["answer_source_snapshot_id"]]["tag"], "callee_question")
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

    def wait_for_two_parents(self, scheduler, task=None, *, reason="clarify both entry paths"):
        task = task or scheduler.new("D", "own_spec")
        task["incoming_versions"] = scheduler.incoming("D")[1]
        review = {"status": "conditional", "reason": reason, "feedback": [
            {"kind": "upstream", "target_component_id": cid, "call_ids": [call]}
            for cid, call in [("B", "bd"), ("C", "cd")]]}
        scheduler.records["D"].setdefault("reviews", []).append({
            "review": review, "incoming_versions": deepcopy(task["incoming_versions"])})
        self.assertTrue(scheduler.questions(task, review))
        return task

    def review_answer(self, scheduler, authority, answer, *, status="approved"):
        scheduler.task_input(authority)
        scheduler.merge(authority, {"value": {"answers": {authority["returns"][0]: answer}}})
        review_task = scheduler.task_input(authority)
        scheduler.review(authority, {"value": {"component_id": authority["component_id"],
                                              "tag": authority["tag"], "status": status}}, review_task)

    def test_answer_amendment_and_withdrawal_persist_through_restart(self):
        state, graph, scheduler = self.settled()
        waiting = scheduler.new("D", "initial")
        waiting["incoming_versions"] = scheduler.incoming("D")[1]
        self.assertTrue(scheduler.questions(waiting, {"status": "conditional", "questions": [
            {"target_component_id": "B", "call_ids": ["bd"], "question": question}
            for question in ("capacity", "ownership")]}))
        authority = scheduler.active("B")
        amended, withdrawn = authority["returns"]

        def write(answers):
            scheduler.task_input(authority)
            scheduler.merge(authority, {"value": answers})
            return scheduler.task_input(authority)

        def verdict(submitted, status):
            scheduler.review(authority, {"value": {"component_id": "B", "tag": authority["tag"],
                                                   "status": status, "reason": "reviewed proof"}}, submitted)

        first = write({"answers": {amended: "old capacity argument", withdrawn: "old ownership argument"}})
        verdict(first, "revise")
        second = write({"answers": {amended: "corrected capacity argument"},
                        "withdrawn_answers": {withdrawn: "ownership is still unproved"}})
        verdict(second, "revise")

        state = json.loads(json.dumps(state))
        scheduler = Scheduler(state, graph, 1)
        authority = scheduler.active("B")
        row = state["components"]["B"]
        third = write({"answers": {}, "no_change_reason": "no additional changes"})
        self.assertEqual(third["active_answers"], {amended: "corrected capacity argument"})
        self.assertEqual(history_context(row)["current_snapshot"]["writer"]["answer_sources"], {amended: second["snapshot_id"]})
        self.assertEqual(read_history(row, {"snapshot_id": first["snapshot_id"]})["writer"]["answers"],
                         {amended: "old capacity argument", withdrawn: "old ownership argument"})
        self.assertEqual(read_history(row, {"snapshot_id": second["snapshot_id"]})["writer"]["withdrawn_answers"],
                         {withdrawn: "ownership is still unproved"})
        verdict(third, "approved")
        replies = {link["feedback_id"]: link for link in state["run"]["feedback"]}
        self.assertEqual(replies[amended]["answer"], "corrected capacity argument")
        self.assertEqual(replies[amended]["answer_snapshot_id"], third["snapshot_id"])
        self.assertEqual(replies[amended]["answer_source_snapshot_id"], second["snapshot_id"])
        self.assertIsNone(replies[withdrawn]["answer"])

    def test_synthetic_conditional_disposition_does_not_deliver_unreviewed_answer(self):
        state, _, scheduler = self.settled()
        waiting = self.wait_for_two_parents(scheduler)
        authority = scheduler.active("B")
        answer_id, = authority["returns"]
        scheduler.task_input(authority)
        scheduler.merge(authority, {"value": {"answers": {answer_id: "writer proposed capacity proof"}}})
        scheduler.finish(authority, "conditional", "upstream evidence never arrived")
        scheduler.finish(scheduler.active("C"), "conditional")
        link = next(item for item in state["run"]["feedback"] if item["feedback_id"] == answer_id)
        self.assertIsNone(link["answer"])
        self.assertEqual(waiting["step"], "done")

    def test_stale_or_blocked_review_does_not_deliver_answer(self):
        for stale in (False, True):
            with self.subTest(stale=stale):
                state, _, scheduler = self.settled()
                self.wait_for_two_parents(scheduler)
                authority = scheduler.active("B")
                answer_id, = authority["returns"]
                scheduler.task_input(authority)
                scheduler.merge(authority, {"value": {"answers": {answer_id: "capacity proof"}}})
                submitted = scheduler.task_input(authority)
                if stale:
                    state["components"]["A"]["published_supplies"]["ab"] = digest("new capacity")
                scheduler.review(authority, {"value": {"component_id": "B", "tag": authority["tag"],
                                                      "status": "approved" if stale else "blocked"}}, submitted)
                link = next(item for item in state["run"]["feedback"] if item["feedback_id"] == answer_id)
                self.assertEqual(link["status"], "waiting" if stale else "returned")
                self.assertIsNone(link.get("answer"))
                self.assertNotIn("answer_snapshot_id", link)

    def test_all_upstream_replies_are_combined_independent_of_return_order(self):
        for order in [("B", "C"), ("C", "B")]:
            with self.subTest(order=order):
                _, _, scheduler = self.settled()
                scheduler.revoke("C", reason="already lacks published evidence", source="C")
                waiting = self.wait_for_two_parents(scheduler)
                for index, cid in enumerate(order):
                    authority = scheduler.active(cid)
                    if cid == "B":
                        self.review_answer(scheduler, authority, "B proves capacity")
                    else:
                        scheduler.finish(authority, "blocked")
                    if index == 0:
                        self.assertEqual(waiting["step"], "waiting")
                        self.assertEqual(len(waiting["awaiting"]), 1)
                self.assertEqual((waiting["step"], waiting["tag"]), ("write", "upstream_change"))
                replies = {item["target_component_id"]: item for item in waiting["feedback"]}
                self.assertEqual(replies["B"]["answer"], "B proves capacity")
                self.assertEqual(replies["C"]["outcome"], "blocked")
                self.assertEqual(waiting["awaiting"], [])
                self.assertNotIn("awaiting_batch", waiting)

    def test_current_batch_resumes_after_checkpoint_with_earlier_answer(self):
        for legacy in (False, True):
            with self.subTest(legacy=legacy):
                state, graph, scheduler = self.settled()
                scheduler.revoke("C", reason="already lacks published evidence", source="C")
                waiting = self.wait_for_two_parents(scheduler)
                self.review_answer(scheduler, scheduler.active("B"), "B proves capacity", status="conditional")
                if legacy:
                    waiting.pop("awaiting_batch")
                restored = json.loads(json.dumps(state))
                resumed = Scheduler(restored, graph, 1)
                self.assertEqual(resumed.active("D")["step"], "waiting")
                resumed.finish(resumed.active("C"), "blocked")
                self.assertEqual(resumed.active("D")["step"], "write")

    def test_waiting_local_revision_resumes_from_new_and_legacy_checkpoints(self):
        for legacy in (False, True):
            with self.subTest(legacy=legacy):
                state, graph, scheduler = self.settled()
                waiting = scheduler.new("B", "own_spec")
                submitted = scheduler.task_input(waiting)
                scheduler.merge(waiting, self.writer(submitted, graph, state["components"]))
                submitted = scheduler.task_input(waiting)
                report = self.mixed_revision()
                if legacy:
                    report["feedback"][1].pop("issue_index")
                scheduler.review(waiting, {"value": report}, submitted)
                self.assertEqual(waiting["step"], "waiting")
                pending = waiting["pending_local_revision"]
                self.assertEqual(len(pending["issue_ids"]), 1)
                if legacy:
                    waiting.pop("pending_local_revision")
                resumed = Scheduler(json.loads(json.dumps(state)), graph, 1)
                resumed.finish(resumed.active("A"), "approved")
                local = resumed.active("B")
                self.assertEqual((local["step"], local["tag"]), ("write", "own_spec"))
                self.assertEqual(resumed.task_input(local)["pending_local_revision"], pending)

    def test_earlier_batch_answer_does_not_reopen_new_batch_without_evidence(self):
        for legacy in (False, True):
            with self.subTest(legacy=legacy):
                state, _, scheduler = self.settled()
                waiting = self.wait_for_two_parents(scheduler)
                self.review_answer(scheduler, scheduler.active("B"), "first answer")
                scheduler.finish(scheduler.active("C"), "conditional")
                self.assertEqual(waiting["step"], "write")
                self.wait_for_two_parents(scheduler, waiting, reason="ask a different question")
                scheduler.finish(scheduler.active("B"), "conditional")
                if legacy:
                    waiting.pop("awaiting_batch")
                scheduler.finish(scheduler.active("C"), "conditional")
                self.assertEqual(waiting["step"], "done")
                self.assertEqual(state["components"]["D"]["status"], "conditional")
                self.assertEqual(len(waiting["feedback"]), 4)

    def test_changed_incoming_version_resumes_after_last_reply_is_blocked(self):
        state, _, scheduler = self.settled()
        waiting = self.wait_for_two_parents(scheduler)
        state["components"]["B"]["published_supplies"]["bd"] = digest("changed capacity")
        scheduler.finish(scheduler.active("B"), "blocked")
        self.assertEqual(waiting["step"], "waiting")
        scheduler.finish(scheduler.active("C"), "blocked")
        self.assertEqual((waiting["step"], waiting["tag"]), ("write", "upstream_change"))

    def test_lower_question_does_not_preempt_authority_waiting_for_its_parent(self):
        _, _, scheduler = self.settled()
        middle = scheduler.new("B", "own_spec")
        middle["incoming_versions"] = scheduler.incoming("B")[1]
        self.assertTrue(scheduler.questions(middle, {"status": "conditional", "reason": "clarify A", "feedback": [
            {"kind": "upstream", "target_component_id": "A", "call_ids": ["ab"]}]}))
        lower = self.wait_for_two_parents(scheduler)
        self.assertEqual(middle["step"], "waiting")
        scheduler.finish(scheduler.active("C"), "approved")
        self.assertEqual(lower["step"], "waiting")
        self.review_answer(scheduler, scheduler.active("A"), "A proves capacity")
        self.assertEqual(middle["step"], "write")
        self.assertEqual(lower["step"], "waiting")
        self.review_answer(scheduler, middle, "B propagates capacity")
        self.assertEqual(lower["step"], "write")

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

    def test_blocked_authority_revokes_transitive_publications_and_repair_can_republish(self):
        state, graph, scheduler = self.settled()
        rows = state["components"]
        for row in rows.values():
            row.update(final_status="approved", final_reason="verified", current_reverse_id="old")
        versions = {cid: dict(row["published_supplies"]) for cid, row in rows.items()}
        history = {cid: deepcopy(row["supply_versions"]) for cid, row in rows.items()}

        blocked = scheduler.new("A", "callee_question")
        scheduler.finish(blocked, "blocked", "a valid input refutes the old supply")
        self.assertEqual(blocked["supply_changes"]["ab"], {"before": versions["A"]["ab"], "after": None})
        self.assertIsNone(scheduler.active("A"))
        self.assertEqual({task["component_id"] for task in scheduler.tasks if task["step"] == "write"}, {"B", "C", "D"})
        for cid, row in rows.items():
            self.assertEqual(row["published_supplies"], {})
            self.assertEqual(row["supply_versions"], history[cid])
            self.assertNotIn("final_status", row)
            self.assertNotIn("current_reverse_id", row)
        self.assertEqual(rows["B"]["status"], "conditional")
        self.assertEqual(rows["D"]["status"], "conditional")
        missing = scheduler.task_input(scheduler.active("B"))
        self.assertEqual(missing["incoming_supplies"], {"ab": None})
        self.assertIn("ab", graph.calls)
        self.assertEqual(rows["B"]["publication_revocations"][0]["supply_changes"]["bd"],
                         {"before": versions["B"]["bd"], "after": None})
        self.assertEqual(scheduler.revoke("B", reason="already withdrawn", source="A"), {})
        self.assertEqual(len(rows["B"]["publication_revocations"]), 1)

        restored = json.loads(json.dumps(state))
        scheduler = Scheduler(restored, graph, 1)
        repaired = scheduler.new("A", "own_spec")
        scheduler.finish(repaired, "approved")
        self.assertEqual(repaired["supply_changes"]["ab"], {"before": None, "after": versions["A"]["ab"]})
        for cid in ("B", "C", "D"):
            task = scheduler.active(cid)
            scheduler.task_input(task)
            scheduler.finish(task, "approved")
        self.assertEqual(scheduler.incoming("D")[1], {"bd": versions["B"]["bd"], "cd": versions["C"]["cd"]})
        self.assertEqual(restored["components"]["D"]["status"], "approved")

    def test_current_spec_error_revokes_even_when_revision_budget_pauses(self):
        state, graph, scheduler = self.settled()
        task = scheduler.new("A", "own_spec")
        task["attempts"]["own_spec"] = 1
        submitted = scheduler.task_input(task)
        scheduler.merge(task, self.writer(submitted, graph, state["components"]))
        submitted = scheduler.task_input(task)
        scheduler.review(task, {"value": {"status": "revise", "reason": "unsupported published capacity",
            "issues": [{"kind": "spec_error", "requirement": "capacity", "call_ids": ["ab"],
                        "reason": "published capacity is not supported"}]}}, submitted)
        self.assertEqual(task["step"], "paused")
        self.assertEqual(scheduler.incoming("B")[1], {"ab": None})
        self.assertEqual(scheduler.incoming("D")[1], {"bd": None, "cd": None})

    def test_runtime_pause_preserves_previously_approved_publication(self):
        state, _, scheduler = self.settled()
        before = deepcopy(state["components"]["A"]["published_supplies"])
        task = scheduler.new("A", "callee_question")
        scheduler.pause(task, "runtime budget exhausted", "timeout")
        self.assertEqual(state["components"]["A"]["published_supplies"], before)
        self.assertNotIn("publication_revocations", state["components"]["A"])
        self.assertIsNone(scheduler.active("B"))

    def test_publication_grounded_with_missing_input_is_revoked_when_input_returns(self):
        state, _, scheduler = self.settled()
        scheduler.finish(scheduler.new("A", "callee_question"), "blocked")
        callee = scheduler.active("B")
        self.assertEqual(scheduler.task_input(callee)["incoming_versions"], {"ab": None})
        scheduler.finish(callee, "approved")
        middle = state["components"]["B"]
        self.assertEqual(middle["published_incoming_versions"], {"ab": None})
        self.assertIsNotNone(scheduler.incoming("D")[1]["bd"])

        scheduler.finish(scheduler.new("A", "own_spec"), "approved")
        self.assertEqual(middle["status"], "conditional")
        self.assertIsNone(scheduler.incoming("D")[1]["bd"])
        self.assertEqual(middle["publication_revocations"][-1]["incoming_versions"], {"ab": None})

    def test_stale_review_cannot_publish(self):
        state, graph, scheduler = self.settled()
        task = scheduler.new("B", "upstream_change")
        task["incoming_versions"] = scheduler.incoming("B")[1]
        task["step"] = "review"
        task["staged"] = {"draft_version": draft_version(state["components"]["B"]), "material_references": []}
        submitted = scheduler.task_input(task)
        state["components"]["A"]["published_supplies"]["ab"] = digest("new terms")
        scheduler.review(task, {"value": {"status": "approved", "issues": [
            {"kind": "proof_gap", "requirement": "caller fact", "call_ids": ["ab"], "reason": "old fact"}]}}, submitted)
        self.assertEqual(task["step"], "write")
        self.assertEqual(task["tag"], "upstream_change")
        self.assertTrue(state["components"]["B"]["reviews"][-1]["stale"])
        self.assertNotIn("issues", state["components"]["B"])
        self.assertEqual(state["components"]["B"]["reviews"][-1]["snapshot_id"], submitted["snapshot_id"])

    def test_history_pages_index_and_returns_detached_snapshot(self):
        row = {"specs": {"a": {"body": "old"}}, "supplies": [], "common_needs": [{"need": "bound"}]}
        old = save_snapshot(row, task_id="write-one", tag="initial", input_versions={"incoming_versions": None})
        row["specs"]["a"]["body"] = "new"
        row["common_needs"][0]["need"] = "new bound"
        new = save_snapshot(row, task_id="write-two", tag="own_spec", input_versions={"incoming_versions": {}})
        page = read_history(row, {"limit": 1})
        self.assertEqual(page["items"][0]["snapshot_id"], new)
        older = read_history(row, {"limit": 1, "offset": page["next_offset"]})
        self.assertEqual(older["items"][0]["snapshot_id"], old)
        self.assertIsNone(older["next_offset"])
        snapshot = read_history(row, {"snapshot_id": old})
        self.assertEqual(snapshot["specs"]["a"]["body"], "old")
        snapshot["common_needs"][0]["need"] = "changed copy"
        self.assertEqual(read_history(row, {"snapshot_id": old})["common_needs"], [{"need": "bound"}])
        self.assertTrue(history_context(row)["latest_diff"]["common_needs_changed"])
        with self.assertRaisesRegex(ValueError, "limit"):
            read_history(row, {"limit": 21})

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

    def test_persistent_issue_prevents_approval_without_explicit_closure(self):
        state, graph = fixture()
        issue = {"kind": "spec_error", "requirement": "valid result", "call_ids": [], "reason": "missing error case"}
        def model(task, *args, **kwargs):
            if task["kind"] == "write":
                result = self.writer(task, *args, **kwargs)
                if task["component_id"] == "A" and task["tag"] == "own_spec":
                    key, = state["components"]["A"]["issues"]
                    result["value"].update(specs={"a": {"body": "a revised"}},
                                           change_reason="state the error return", issue_answers={key: "draft revised"})
                return result
            report = {"component_id": task["component_id"], "tag": task["tag"], "status": "approved"}
            if task["component_id"] == "A" and task["tag"] == "initial":
                report.update(status="revise", issues=[issue])
            return {"value": report}
        self.run_model(state, graph, model)
        row = state["components"]["A"]
        key, = row["issues"]
        old, new = row["snapshots"]
        self.assertEqual(row["status"], "conditional")
        self.assertEqual(row["issues"][key]["status"], "open")
        self.assertEqual([review["snapshot_id"] for review in row["reviews"]], [old, new])
        self.assertEqual(read_history(row, {"snapshot_id": old})["specs"], {"a": {"body": "a"}})
        self.assertEqual(history_context(row)["current_snapshot"]["writer"]["issue_answers"], {key: "draft revised"})
        self.assertEqual(history_context(row)["latest_diff"]["spec_ids"], ["a"])

    def test_reusing_issue_id_deduplicates_unchanged_upstream_evidence(self):
        state, graph = fixture()
        issue = {"kind": "proof_gap", "requirement": "valid result", "call_ids": ["ab"], "reason": "missing capacity"}
        seen = []
        def model(task, *args, **kwargs):
            cid, tag = task["component_id"], task["tag"]
            seen.append((cid, tag, task["kind"]))
            if task["kind"] == "write":
                result = self.writer(task, *args, **kwargs)
                if tag == "callee_question":
                    result["value"]["answers"] = {task["feedback"][0]["feedback_id"]: "source proof"}
                return result
            report = {"component_id": cid, "tag": tag, "status": "approved"}
            if cid == "B":
                item = {"kind": "upstream", "target_component_id": "A", "call_ids": ["ab"]}
                report.update(status="conditional", reason=f"capacity wording {tag}", feedback=[item])
                if tag == "initial":
                    item["issue_index"] = 0
                    report["issues"] = [issue]
                else:
                    issue_id, = state["components"][cid]["issues"]
                    item["issue_id"] = issue_id
                    report["issue_updates"] = [{"issue_id": issue_id, "status": "open", "reason": "still the same gap"}]
            return {"value": report}
        self.run_model(state, graph, model)
        self.assertEqual(seen.count(("A", "callee_question", "write")), 1)
        self.assertEqual(len(state["run"]["feedback"]), 1)
        self.assertEqual(state["components"]["B"]["status"], "conditional")

    def test_identical_revision_evidence_settles_with_open_issue(self):
        state, graph = fixture()
        seen = []
        def model(task, *args, **kwargs):
            cid, tag = task["component_id"], task["tag"]
            seen.append((cid, tag, task["kind"]))
            if task["kind"] == "write":
                result = self.writer(task, *args, **kwargs)
                result["value"]["change_reason"] = f"worded differently {tag}"
                return result
            report = {"component_id": cid, "tag": tag, "status": "approved"}
            if cid == "A":
                report.update(status="revise", reason="missing failure guarantee")
                if tag == "initial":
                    report["issues"] = [{"kind": "spec_error", "requirement": "result", "call_ids": [], "reason": "failure"}]
                else:
                    issue_id, = state["components"][cid]["issues"]
                    report["issue_updates"] = [{"issue_id": issue_id, "status": "open", "reason": "still missing"}]
            return {"value": report}
        self.run_model(state, graph, model, max_revisions=float("inf"))
        self.assertEqual(seen.count(("A", "own_spec", "write")), 1)
        self.assertEqual(state["components"]["A"]["status"], "conditional")
        self.assertNotIn("published_supplies", state["components"]["A"])
        self.assertEqual(state["run"]["phase"], "reflecting")

    def test_unchanged_mixed_review_does_not_repeat_own_spec(self):
        state, graph = fixture()
        seen = []
        def model(task, *args, **kwargs):
            cid, tag = task["component_id"], task["tag"]
            if task["kind"] == "write":
                seen.append((cid, tag))
                return self.writer(task, *args, **kwargs)
            if cid != "B":
                return {"value": {"component_id": cid, "tag": tag, "status": "approved"}}
            report = {**self.mixed_revision(), "tag": tag}
            if tag != "initial":
                issue_ids = {issue["kind"]: ident for ident, issue in state["components"]["B"]["issues"].items()}
                report.pop("issues")
                report["issue_updates"] = [{"issue_id": ident, "status": "open", "reason": "still unresolved"}
                                           for ident in issue_ids.values()]
                for item, kind in zip(report["feedback"], ("proof_gap", "spec_error")):
                    item.pop("issue_index")
                    item["issue_id"] = issue_ids[kind]
            return {"value": report}

        self.run_model(state, graph, model, max_revisions=float("inf"))
        self.assertEqual(seen.count(("B", "own_spec")), 1)
        self.assertEqual(seen.count(("A", "callee_question")), 1)
        row = state["components"]["B"]
        self.assertEqual(row["status"], "conditional")
        self.assertEqual({issue["status"] for issue in row["issues"].values()}, {"open"})
        self.assertEqual(row["reviews"][-1]["reported_status"], "revise")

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
                        {"kind": "own_spec", "target_component_id": cid, "call_ids": [], "issue_index": 0}],
                        issues=[{"requirement": "failure behavior", "call_ids": [], "kind": "spec_error", "reason": "missing case"}])
                else:
                    report["status"] = "approved"
                    if cid == "ab":
                        issue_id, = packet["history"]["open_issues"]
                        report["issue_updates"] = [{"issue_id": issue_id, "status": "resolved", "reason": "checked failure path"}]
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
