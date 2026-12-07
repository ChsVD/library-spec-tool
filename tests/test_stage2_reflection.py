"""Semantic reverse matching, grounding, conservative attribution and restart."""
import copy
import json
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from stage2.inputs import digest
from stage2.result import function_draft, save_review
from stage2.reverse import reflect


class Materials:
    paths = {}
    contracts = {}


def build(edges, *, conditions=None, posts=None):
    ids = set(edges) | {child for children in edges.values() for child in children}
    records, outgoing = {}, {}
    for ident in sorted(ids):
        sites, supplies = {}, []
        for target in edges.get(ident, []):
            key = ident + target
            sites[key] = {"callee": target, "kind": "internal"}
            supplies.append({"call_ids": [key], "condition": "allocation succeeds", "available": "size n is positive",
                             "needed": "writable storage for n bytes"})
        spec = {"signature": ident + "(n)", "pre_condition": "n is positive",
                "post_condition": (posts or {}).get(ident, "returns n bytes of writable storage")}
        conditional = bool(supplies) or ident in (conditions or {})
        reason = (conditions or {}).get(ident, "仅待下层兑现：成功分配的存储足够写入 n 字节。")
        row = {"spec": spec, "spec_version": digest(spec), "supplies": supplies,
               "status": "conditional" if conditional else "approved", "evidence": [], "common_needs": [],
               "published_supplies": {key: digest({k: supply[k] for k in ("condition", "available", "needed")})
                                      for supply in supplies for key in supply["call_ids"]}}
        row["_review"] = {"status": row["status"], **({"reason": reason} if conditional else {})}
        records[ident], outgoing[ident] = row, sites
    for ident, row in records.items():
        incoming = {key: records[caller]["published_supplies"][key]
                    for caller, sites in outgoing.items() for key, site in sites.items() if site["callee"] == ident}
        save_review(row, row.pop("_review"), "forward", incoming_versions=incoming,
                    outgoing_versions=row["published_supplies"], material_refs=[])
    return {"schema_version": 4, "records": records}, SimpleNamespace(outgoing=outgoing)


class SemanticModel:
    def __init__(self):
        self.calls = []

    def __call__(self, role, ident):
        def model(messages, *, timeout):
            assert role == "reverse"
            assert "可用工具 read" not in messages[0]["content"]
            assert "正向审核没有补读" not in messages[0]["content"]
            packet = json.loads(messages[1]["content"])
            self.calls.append((ident, packet))
            weak = any("one byte" in pair["verified_spec"]["post_condition"] for pair in packet["pairs"])
            report = ({"status": "conditional", "reason": "仅保证一个字节，不能满足 n 字节的可写需求。"}
                      if weak else {"status": "approved"})
            return json.dumps({"tool": "finish", "report": report})
        return model


class ReflectionTests(unittest.TestCase):
    def run_reverse(self, state, graph, model=None, checkpoint=None):
        model = model or SemanticModel()
        reflect(state, graph, Materials(), model, timeout=3, on_checkpoint=checkpoint)
        return model

    def test_chain_uses_only_direct_supplies_and_verified_callee_specs(self):
        state, graph = build({"A": ["B"], "B": ["C"], "C": []})
        model = self.run_reverse(state, graph)
        self.assertEqual([ident for ident, _ in model.calls], ["B", "A"])
        self.assertTrue(all(r["final_status"] == "approved" for r in state["records"].values()))
        for ident, packet in model.calls:
            self.assertEqual(set(packet), {"pairs"})
            self.assertEqual(len(packet["pairs"]), 1)
            pair = packet["pairs"][0]
            self.assertEqual(set(pair), {"supply", "verified_spec"})
            self.assertEqual(set(pair["supply"]), {"condition", "available", "needed"})
            self.assertEqual(pair["verified_spec"]["signature"], {"A": "B(n)", "B": "C(n)"}[ident])
        self.assertEqual(function_draft(state, "A")["assumptions"], [])

    def test_weak_callee_does_not_meet_supply_or_unlock_parent(self):
        state, graph = build({"A": ["B"], "B": ["C"], "C": []}, posts={"C": "returns one byte"})
        model = self.run_reverse(state, graph)
        self.assertEqual([ident for ident, _ in model.calls], ["B"])
        self.assertEqual(state["records"]["B"]["final_status"], "conditional")
        self.assertIn("一个字节", state["records"]["B"]["final_reason"])
        self.assertEqual(state["records"]["A"]["final_status"], "conditional")

    def test_unrelated_and_mixed_assumptions_survive_matching_lower_spec(self):
        for reason in ["环境的环形槽位数 N 大于零尚待证。",
                       "下层需提供可写存储；另外环境的槽位数 N 大于零仍待证。"]:
            with self.subTest(reason=reason):
                state, graph = build({"B": ["C"], "C": []}, conditions={"B": reason})
                model = self.run_reverse(state, graph)
                self.assertEqual(len(model.calls), 0)
                self.assertEqual(state["records"]["B"]["final_status"], "conditional")
                self.assertEqual(state["records"]["B"]["final_reason"], reason)
                self.assertEqual(function_draft(state, "B")["assumptions"][0]["clause"], reason)

    def test_unsatisfied_callee_precondition_is_a_semantic_missing_fact(self):
        state, graph = build({"B": ["C"], "C": []})
        child = state["records"]["C"]
        child["spec"]["pre_condition"] = "n is at least 64"
        child["spec_version"] = digest(child["spec"])
        child["reviews"][child["current_review_id"]]["spec_version"] = child["spec_version"]
        def factory(role, ident):
            def model(messages, *, timeout):
                packet = json.loads(messages[1]["content"])
                self.assertEqual(packet["pairs"][0]["supply"]["available"], "size n is positive")
                self.assertEqual(packet["pairs"][0]["verified_spec"]["pre_condition"], "n is at least 64")
                return json.dumps({"tool": "finish", "report": {"status": "conditional",
                    "reason": "供给仅有 n>0，未满足被调函数的 n>=64 前提。"}})
            return model
        self.run_reverse(state, graph, model=factory)
        self.assertEqual(state["records"]["B"]["final_status"], "conditional")
        self.assertIn("n>=64", state["records"]["B"]["final_reason"])

    def test_identical_direct_uses_are_merged_before_model_dispatch(self):
        state, graph = build({"B": ["C", "C"], "C": []})
        # A second call to the same callee has identical terms.
        row = state["records"]["B"]
        row["supplies"] = row["supplies"][:1]
        row["supplies"][0]["call_ids"].append("BC2")
        graph.outgoing["B"]["BC2"] = {"callee": "C", "kind": "internal"}
        row["published_supplies"]["BC2"] = row["published_supplies"]["BC"]
        row["reviews"][row["current_review_id"]]["outgoing_versions"] = dict(row["published_supplies"])
        model = self.run_reverse(state, graph)
        self.assertEqual(len(model.calls[0][1]["pairs"]), 1)

    def test_no_callee_cannot_vacuously_discharge_condition(self):
        state, graph = build({"B": []}, conditions={"B": "仅待下层兑现：尚无依据。"})
        model = self.run_reverse(state, graph)
        self.assertEqual(model.calls, [])
        self.assertEqual(state["records"]["B"]["final_status"], "conditional")

    def test_unsupported_cycle_does_not_prove_itself(self):
        state, graph = build({"A": ["B"], "B": ["A"]})
        self.assertEqual(self.run_reverse(state, graph).calls, [])
        self.assertTrue(all(r["final_status"] == "conditional" for r in state["records"].values()))

    def test_cached_semantic_reviews_survive_restart(self):
        state, graph = build({"A": ["B"], "B": ["C"], "C": []})
        checkpoints = []
        self.run_reverse(state, graph, checkpoint=lambda: checkpoints.append(copy.deepcopy(state)))
        self.assertGreater(len(checkpoints), 1)
        resumed = json.loads(json.dumps(checkpoints[0]))
        model = self.run_reverse(resumed, graph)
        self.assertEqual([ident for ident, _ in model.calls], ["A"])
        self.assertTrue(all(r["final_status"] == "approved" for r in resumed["records"].values()))
        self.assertEqual(self.run_reverse(resumed, graph).calls, [])

    def test_changed_verified_spec_invalidates_cached_matching(self):
        state, graph = build({"B": ["C"], "C": []})
        self.run_reverse(state, graph)
        child = state["records"]["C"]
        child["spec"]["post_condition"] = "returns one byte"
        child["spec_version"] = digest(child["spec"])
        save_review(child, {"status": "approved"}, "changed", incoming_versions={"BC": state["records"]["B"]["published_supplies"]["BC"]},
                    outgoing_versions={}, material_refs=[])
        model = self.run_reverse(state, graph)
        self.assertEqual(len(model.calls), 1)
        self.assertEqual(state["records"]["B"]["final_status"], "conditional")

    def test_stale_forward_review_cannot_become_reverse_evidence(self):
        state, graph = build({"A": ["B"], "B": ["C"], "C": []})
        state["records"]["A"]["published_supplies"]["AB"] = "changed"
        model = self.run_reverse(state, graph)
        self.assertEqual(model.calls, [])
        self.assertEqual(state["records"]["B"]["final_status"], "conditional")

    def test_long_caller_first_chain_uses_one_index_and_one_visit_per_review(self):
        import stage2.reverse as reverse
        length = 200
        names = [f"fn-{index:04}" for index in range(length + 1)]
        state, graph = build({name: [names[index + 1]] if index < length else []
                              for index, name in enumerate(names)})
        checkpoints = []
        with patch("stage2.reverse.published_versions", wraps=reverse.published_versions) as index, \
                patch("stage2.result.published_versions", side_effect=AssertionError("rebuilt global index")), \
                patch("stage2.reverse.packet_for", wraps=reverse.packet_for) as packets:
            model = self.run_reverse(state, graph, checkpoint=lambda: checkpoints.append(True))
        self.assertEqual(index.call_count, 1)
        self.assertEqual(packets.call_count, length)
        self.assertEqual(len(model.calls), length)
        self.assertEqual(len(checkpoints), length)
        self.assertTrue(all(row["final_status"] == "approved" for row in state["records"].values()))
        checkpoints.clear()
        self.assertEqual(self.run_reverse(state, graph, checkpoint=lambda: checkpoints.append(True)).calls, [])
        self.assertEqual(checkpoints, [])

    def test_valid_counterexample_is_preserved(self):
        state, graph = build({"B": ["C"], "C": []})
        row = state["records"]["B"]
        counterexample = "分配器合法返回 NULL；实现检查前写入，违反失败时安全返回的承诺。"
        row["status"] = "blocked"
        row["reviews"][row["current_review_id"]]["review"] = {"status": "blocked", "reason": counterexample}
        self.assertEqual(self.run_reverse(state, graph).calls, [])
        self.assertEqual(row["final_status"], "blocked")
        self.assertEqual(row["reviews"][row["current_review_id"]]["review"]["reason"], counterexample)


if __name__ == "__main__":
    unittest.main()
