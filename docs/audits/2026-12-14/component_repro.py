
from types import SimpleNamespace
from unittest.mock import Mock
from tests.test_component_schedule import ComponentScheduleTests, fixture
from stage2_component.result import reflect

test = ComponentScheduleTests()
gap = {"kind": "proof_gap", "requirement": "capacity", "call_ids": ["ab"], "reason": "capacity proof missing"}
error = {"kind": "spec_error", "requirement": "error propagation", "call_ids": [], "reason": "wrong return clause"}

def issue_feedback(kind, group, calls, index):
    return {"kind": kind, "target_component_id": group, "call_ids": calls, "issue_index": index}

def replay(case):
    state, graph = fixture()
    steps = []
    if case == "stale_publication":
        state["components"].pop("D")
        graph.groups.pop("D")
        graph.calls = {key: graph.calls[key] for key in ("ab", "ac")}
        graph.outgoing = {ident: {key: site for key, site in graph.calls.items() if site["caller"] == ident}
                          for members in graph.groups.values() for ident in members}

    def model(task, *args, **kwargs):
        cid, tag, kind = task["component_id"], task["tag"], task["kind"]
        steps.append((cid, tag, kind))
        if kind == "write":
            result = test.writer(task, *args, **kwargs)
            if case == "answer_lost" and (cid, tag) == ("A", "callee_question"):
                result["value"]["answers"] = {task["feedback"][0]["feedback_id"]: "A proves capacity in branch P"}
            if case == "answer_lost" and (cid, tag) == ("A", "own_spec"):
                result["value"]["specs"]["a"]["body"] = "fixed unrelated result clause"
            if case == "stale_publication" and (cid, tag) == ("A", "callee_question"):
                result["value"]["supplies"][0]["available"] = "capacity may be zero"
            return result
        report = {"component_id": cid, "tag": tag, "status": "approved"}
        if case == "stale_publication":
            if (cid, tag) == ("C", "initial"):
                report.update(status="conditional", reason="clarify caller", issues=[{**gap, "call_ids": ["ac"]}],
                              feedback=[issue_feedback("upstream", "A", ["ac"], 0)])
            if (cid, tag) == ("A", "callee_question"):
                report.update(status="blocked", reason="zero capacity refutes earlier promise", issues=[
                    {"kind": "counterexample", "requirement": "provide nonzero capacity", "call_ids": ["ab"],
                     "reason": "a valid input passes zero capacity to B"}])
        if case == "answer_lost":
            if (cid, tag) == ("B", "initial"):
                report.update(status="conditional", reason="need caller capacity", issues=[gap],
                              feedback=[issue_feedback("upstream", "A", ["ab"], 0)])
            if (cid, tag) == ("A", "callee_question"):
                report.update(status="revise", reason="unrelated clause is inaccurate", issues=[error],
                              feedback=[issue_feedback("own_spec", "A", [], 0)])
            if (cid, tag) == ("A", "own_spec"):
                issue_id, = state["components"]["A"]["issues"]
                report["issue_updates"] = [{"issue_id": issue_id, "status": "resolved", "reason": "clause fixed"}]
        if case == "own_spec_lost" and (cid, tag) == ("B", "initial"):
            report.update(status="revise", reason="missing capacity proof and wrong return clause", issues=[gap, error],
                          feedback=[issue_feedback("upstream", "A", ["ab"], 0), issue_feedback("own_spec", "B", [], 1)])
        return {"value": report}

    test.run_model(state, graph, model)
    a, b = (state["components"][cid] for cid in ("A", "B"))
    if case == "stale_publication":
        reflect(state, graph, SimpleNamespace(contracts={}), Mock(side_effect=AssertionError("unexpected reverse")), timeout=2)
        old_hash = a["published_supplies"]["ab"]
        assert a["final_status"] == "blocked" and b["final_status"] == "approved"
        assert b["reviews"][0]["incoming_versions"]["ab"] == old_hash and ("B", "upstream_change", "write") not in steps
        print(case, a["final_status"], b["final_status"], a["supplies"][0]["available"], a["supply_versions"][old_hash]["available"])
    if case == "answer_lost":
        link, = state["run"]["feedback"]
        prior_answers = [snapshot["writer"].get("answers") for snapshot in a["snapshots"].values()]
        assert a["status"] == "approved" and any(prior_answers) and link["answer"] is None
        assert b["status"] == "conditional" and ("B", "upstream_change", "write") not in steps
        print(case, a["status"], prior_answers, link["answer"], b["status"])
    if case == "own_spec_lost":
        assert b["status"] == "conditional" and ("B", "own_spec", "write") not in steps
        print(case, b["status"], b["specs"]["b1"]["body"], "did not dispatch own_spec")

for case in ("stale_publication", "answer_lost", "own_spec_lost"):
    replay(case)
