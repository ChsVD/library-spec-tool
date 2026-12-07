"""Exercise feedback continuations with scripted model responses."""
from collections import Counter
import json
import unittest

import test_stage2_pipeline as fixtures

from stage2.pipeline import run


def ask_caller(packet):
    call, incoming = next(iter(packet["incoming"].items()))
    return {"kind": "upstream", "target_function_id": incoming["caller"], "call_ids": [call]}


def review(packet, *, question=False):
    result = {"tag": packet["task"]["tag"], "status": "approved"}
    if question:
        result.update(status="conditional", reason="The caller's argument range is still unknown.",
                      feedback=[ask_caller(packet)])
    return result



def draft(packet, *, change=False, defer=False):
    task = packet["task"]
    ident, kind, tag = task["function_id"], task["kind"], task["tag"]
    if kind == "write":
        return {
            "tag": tag,
            "spec": {"signature": f"int {ident}(void)", "pre_condition": "true",
                     "post_condition": "returns scratch bytes"},
            "supplies": [{"call_ids": [key], "condition": "always", "available": "argument",
                          "needed": "scratch storage"} for key in packet["required_call_ids"]],
        }
    if defer:
        return {"tag": tag, "spec": packet["spec"]}
    result = {"tag": tag, "answers": {item["feedback_id"]: "The caller bounds the argument before the call."
                                      for item in task["feedback"]}}
    if change:
        result["supplies"] = [{**item, "available": "bounded argument"} for item in packet["fixed_supplies"]]
    return result


class FeedbackStackTests(unittest.TestCase):
    def setUp(self):
        self.fixture = fixtures.PipelineTests()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)

    def pipeline(self, model, **options):
        def factory(role, _):
            def call(messages, *, timeout):
                packet = json.loads(messages[1]["content"])
                if role == "edge":
                    return fixtures.finish({"function_coverage": {"status": "complete", "evidence": ["body"]}})
                return fixtures.finish({"results": {
                    row["task"]["function_id"]: model(role, row, timeout)
                    for row in packet.get("tasks", [packet])
                }})
            return call
        return run(stage1_result=self.fixture.stage1, output=self.fixture.output, model_factory=factory, **options)

    def chain(self):
        self.fixture.define("entry", ["int entry(void) {", "    return b();", "}"])
        self.fixture.define("b", ["int b(void) {", "    return c();", "}"])
        self.fixture.define("c", ["int c(void) { return 0; }"])
        self.fixture.edge("entry", "b", 2)
        self.fixture.edge("b", "c", 2)
        self.fixture.snapshot()

    def siblings(self):
        self.fixture.define("entry", ["int entry(void) {", "    b();", "    return c();", "}"])
        self.fixture.define("b", ["int b(void) { return 0; }"])
        self.fixture.define("c", ["int c(void) { return 0; }"])
        self.fixture.edge("entry", "b", 2)
        self.fixture.edge("entry", "c", 3)
        self.fixture.snapshot()

    def cascade(self, *, unchanged=False, stop=None):
        self.chain()
        sequence, enabled = [], True
        returns = []

        def model(role, packet, _timeout):
            task = packet["task"]
            ident, kind, tag = task["function_id"], task["kind"], task["tag"]
            if enabled and (ident, kind, tag) == ("b", "revise", "upstream_change"):
                if stop == "interrupt":
                    raise KeyboardInterrupt()
                if stop == "runtime":
                    raise RuntimeError("scripted temporary request failure")
            sequence.append((ident, kind, tag))
            if role == "review":
                return review(packet, question=(ident, tag) in {("c", "initial"), ("b", "callee_question")})
            if kind == "revise" and tag == "upstream_change":
                returned = next(item for item in task["feedback"] if item["kind"] == "upstream_change")
                self.assertTrue(returned["answer"])
                returns.append(returned["supply_changes"])
            return draft(packet, defer=(ident, tag) == ("b", "callee_question"),
                         change=not unchanged and (ident, tag) in {
                             ("entry", "callee_question"), ("b", "upstream_change"),
                         })

        if stop == "interrupt":
            with self.assertRaises(KeyboardInterrupt):
                self.pipeline(model, workers=1)
            checkpoint = json.loads((self.fixture.output / "stage2.json").read_text())
            stack, = (stack for stack in checkpoint["run"]["stacks"].values() if stack["status"] == "active")
            self.assertEqual([frame["function_id"] for frame in stack["frames"]], ["c", "b"])
            self.assertEqual(stack["frames"][-1]["tag"], "upstream_change")
            self.assertEqual(checkpoint["run"]["inflight"], [])
        elif stop == "runtime":
            paused = self.pipeline(model, workers=1)
            self.assertEqual(paused["run"]["phase"], "paused")
            self.assertEqual(paused["status"], "in_progress")
        enabled = False
        result = self.pipeline(model, workers=1, resume=bool(stop))
        self.assertEqual(result["status"], "completed")
        self.assertEqual([(ident, tag) for ident, kind, tag in sequence if kind == "revise"], [
            ("b", "callee_question"), ("entry", "callee_question"), ("b", "upstream_change"),
            ("c", "upstream_change"),
        ])
        self.assertEqual([bool(changes) for changes in returns], [not unchanged, not unchanged])
        original, replaced = result["records"]["entry"]["reviews"].values()
        self.assertEqual(original["spec_version"], replaced["spec_version"])
        self.assertNotEqual(original["inputs_sha256"], replaced["inputs_sha256"])
        stored = json.loads((self.fixture.output / "stage2.json").read_text())
        self.assertTrue(all("body_review" not in row for row in stored["functions"].values()))
        self.assertTrue(all("feedback" not in event["task"] for event in stored["run"]["events"]))

    def test_feedback_returns_through_every_frame(self):
        self.cascade()

    def test_supplies_unchanged_but_answer_returns_to_asking_frame(self):
        self.cascade(unchanged=True)

    def test_interruption_after_upstream_approval_restores_return_step(self):
        self.cascade(stop="interrupt")

    def test_runtime_failed_feedback_retries_same_frame(self):
        self.cascade(stop="runtime")

    def test_two_parallel_questions_reuse_one_author_task_and_return_separately(self):
        self.siblings()

        def model(role, packet, _timeout):
            task = packet["task"]
            if role == "review":
                return review(packet, question=task["function_id"] != "entry" and task["tag"] == "initial")
            if task["function_id"] == "entry" and task["kind"] == "revise":
                self.assertCountEqual([item["source_function_id"] for item in task["feedback"]], ["b", "c"])
            return draft(packet)

        result = self.pipeline(model, workers=3)
        self.assertEqual(result["status"], "completed")
        events = result["run"]["events"]
        self.assertEqual(Counter(event["task"]["kind"] for event in events
                                 if event["task"].get("tag") == "callee_question"), {"revise": 1, "review": 1})
        self.assertTrue(any(sorted(item["function_id"] for item in event.get("batch", [])) == ["b", "c"]
                            for event in events))
        self.assertTrue(all(stack["status"] == "closed" for stack in result["run"]["stacks"].values()))

    def test_approval_notifies_other_reviewed_callees_only_when_their_supply_changes(self):
        self.siblings()
        reviewed, revised = [], []

        def model(role, packet, _timeout):
            target, tag = (packet["task"][key] for key in ("function_id", "tag"))
            if role == "review":
                ask = target in {"b", "c"} and tag == "initial" and len(reviewed) == 1
                if target != "entry" and tag == "initial":
                    reviewed.append(target)
                return review(packet, question=ask)
            if tag == "upstream_change":
                revised.append(target)
            return draft(packet, change=tag == "callee_question")

        result = self.pipeline(model, workers=1)
        self.assertEqual(result["status"], "completed")
        self.assertCountEqual(revised, ["b", "c"])

    def test_confirmed_block_returns_to_waiting_frames(self):
        self.chain()

        def model(role, packet, _timeout):
            task = packet["task"]
            if role == "write":
                return draft(packet)
            if task["function_id"] == "entry" and task["tag"] == "callee_question":
                return {"tag": task["tag"], "status": "blocked",
                        "reason": "allocation returns NULL on a legal failing path; writes violate storage safety"}
            return review(packet, question=(task["function_id"], task["tag"]) in {
                ("c", "initial"), ("b", "callee_question")})

        result = self.pipeline(model, workers=1)
        self.assertEqual(result["run"]["phase"], "done")
        self.assertEqual(result["functions"]["entry"]["status"], "blocked")
        for ident in ("b", "c"):
            self.assertEqual(result["functions"][ident]["status"], "conditional")
        for stack in result["run"]["stacks"].values():
            self.assertFalse(any(frame["awaiting"] for frame in stack["frames"]))

    def test_recursive_component_uses_a_shared_first_draft_budget(self):
        self.fixture.define("entry", ["int entry(void) {", "    return b();", "}"])
        self.fixture.define("b", ["int b(void) {", "    return entry();", "}"])
        self.fixture.edge("entry", "b", 2)
        self.fixture.edge("b", "entry", 2)
        self.fixture.snapshot()

        def model(role, packet, _timeout):
            if role == "write":
                return draft(packet)
            self.assertEqual(sum(call["supply"] is not None for call in packet["incoming"].values()), 1)
            return review(packet)

        result = self.pipeline(model, workers=1, first_draft_seconds=2, timeout=5)
        self.assertEqual(result["status"], "completed")
        write, review_event = (event for event in result["run"]["events"] if event["task"]["kind"] != "discover")
        self.assertCountEqual([item["function_id"] for item in write["batch"]], ["entry", "b"])
        self.assertCountEqual([item["function_id"] for item in review_event["batch"]], ["entry", "b"])
        self.assertGreater(write["allowance_seconds"], 2)
        self.assertLessEqual(write["allowance_seconds"], 4)


    def test_partial_review_and_error_count_are_checkpointed_before_retry_and_resume(self):
        self.siblings()
        interrupted = False
        resumed_reviews = []

        def factory(role, _ident):
            def call(messages, *, timeout):
                nonlocal interrupted
                packet = json.loads(messages[1]["content"])
                if role == "edge":
                    return fixtures.finish({"function_coverage": {"status": "complete", "evidence": ["body"]}})
                packets = packet.get("tasks", [packet])
                if role == "review" and {p["task"]["function_id"] for p in packets} == {"b", "c"}:
                    if interrupted:
                        saved = json.loads((self.fixture.output / "stage2.json").read_text())
                        self.assertEqual(saved["records"]["b"]["status"], "approved")
                        error, = saved["records"]["c"]["submission_errors"].values()
                        self.assertEqual(error["attempts"], 1)
                        raise KeyboardInterrupt()
                    interrupted = True
                    return fixtures.finish({"results": {
                        "b": {"tag": "initial", "status": "approved"},
                        "c": {"tag": "initial", "status": "approved", "assumptions": ["unproved"]}}})
                if role == "review" and interrupted:
                    resumed_reviews.extend(p["task"]["function_id"] for p in packets)
                return fixtures.finish({"results": {p["task"]["function_id"]:
                    review(p) if role == "review" else draft(p) for p in packets}})
            return call

        options = dict(stage1_result=self.fixture.stage1, output=self.fixture.output,
                       model_factory=factory, workers=3)
        with self.assertRaises(KeyboardInterrupt):
            run(**options)
        result = run(**options, resume=True)
        self.assertEqual(result["status"], "completed")
        self.assertEqual(resumed_reviews, ["c"])
        self.assertEqual(result["run"]["runtime_counts"]["submission_format"], 1)
        self.assertEqual(len(result["records"]["b"]["reviews"]), 1)

    def test_third_format_error_pauses_only_function_and_explicit_resume_retries_it(self):
        self.siblings()
        failing = True
        seen = []

        def factory(role, _ident):
            def call(messages, *, timeout):
                packet = json.loads(messages[1]["content"])
                if role == "edge":
                    return fixtures.finish({"function_coverage": {"status": "complete", "evidence": ["body"]}})
                packets = packet.get("tasks", [packet])
                rows = {}
                for p in packets:
                    ident = p["task"]["function_id"]
                    if role == "review":
                        seen.append(ident)
                    rows[ident] = (review(p) if role == "review" else draft(p))
                    if failing and role == "review" and ident == "c":
                        rows[ident]["evidence"] = "obsolete field"
                return fixtures.finish({"results": rows})
            return call

        options = dict(stage1_result=self.fixture.stage1, output=self.fixture.output,
                       model_factory=factory, workers=3)
        result = run(**options)
        self.assertEqual(result["run"]["phase"], "paused")
        self.assertEqual(result["records"]["b"]["status"], "approved")
        self.assertEqual(result["run"]["runtime_counts"]["submission_format"], 3)
        failing = False
        seen.clear()
        result = run(**options, resume=True)
        self.assertEqual(result["status"], "completed")
        self.assertEqual(seen, ["c"])
        errors, = result["records"]["c"]["submission_errors"].values()
        self.assertEqual(errors["attempts"], 3)


    def test_partial_result_feedback_is_saved_atomically_and_dispatched_once_after_resume(self):
        self.siblings()
        submitted = False
        enabled = True
        revisions = []
        def factory(role, _ident):
            def call(messages, *, timeout):
                nonlocal submitted
                packet = json.loads(messages[1]["content"])
                if role == "edge":
                    return fixtures.finish({"function_coverage": {"status": "complete", "evidence": ["body"]}})
                packets = packet.get("tasks", [packet])
                if enabled and role == "review" and len(packets) == 2:
                    if submitted:
                        saved = json.loads((self.fixture.output / "stage2.json").read_text())
                        entry_frames = [frame for stack in saved["run"]["stacks"].values()
                                        for frame in stack["frames"] if frame["function_id"] == "entry"]
                        self.assertEqual(len(entry_frames), 1)
                        self.assertEqual(entry_frames[0]["tag"], "callee_question")
                        self.assertEqual(len(entry_frames[0]["returns"]), 1)
                        self.assertEqual(saved["records"]["b"]["status"], "conditional")
                        raise KeyboardInterrupt()
                    submitted = True
                    b = next(p for p in packets if p["task"]["function_id"] == "b")
                    return fixtures.finish({"results": {"b": review(b, question=True),
                        "c": {"tag": "initial", "status": "approved", "local": {}}}})
                rows = {}
                for p in packets:
                    task = p["task"]
                    if role == "write" and task["kind"] == "revise":
                        revisions.append((task["function_id"], task["tag"]))
                    rows[task["function_id"]] = review(p) if role == "review" else draft(p)
                return fixtures.finish({"results": rows})
            return call
        options = dict(stage1_result=self.fixture.stage1, output=self.fixture.output,
                       model_factory=factory, workers=3)
        with self.assertRaises(KeyboardInterrupt):
            run(**options)
        enabled = False
        result = run(**options, resume=True)
        self.assertEqual(result["status"], "completed")
        self.assertEqual(revisions.count(("entry", "callee_question")), 1)
        self.assertEqual(revisions.count(("b", "upstream_change")), 1)
        self.assertEqual(len(result["records"]["b"]["reviews"]), 2)
