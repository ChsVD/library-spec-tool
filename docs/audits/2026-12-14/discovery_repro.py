import json
from unittest.mock import patch

from stage1.graph import build_graph, compute_scope
from stage1.inputs import sha256
from stage2.discovery import discover
from stage2.graph import WorkGraph
from stage2.pipeline import run
from tests.test_stage2_discovery import DiscoveryTests
from tests.test_stage2_pipeline import PipelineTests, finish


def mixed_translation_units():
    test = DiscoveryTests()
    test.setUp()
    try:
        helper = test.function("helper", 1)
        entry = test.function("entry", 2)
        text = "void helper(void) {}\nvoid entry(void) { helper(); }\n"
        direct = test.indexed_calls(entry, helper)
        direct["calls"][0]["value"] = None
        indirect = {
            "source": str(test.path.with_name("other.c")),
            "declarations": {"entry": entry},
            "value_flow": {},
            "calls": [{**direct["calls"][0], "callee": None}],
        }
        materials = test.material(text, indexed=direct)
        index = test.root / "value-flow.jsonl"
        with index.open("a") as stream:
            stream.write(json.dumps(indirect) + "\n")
        test.stage1["provenance"]["value_flow_index_sha256"] = sha256(index)
        project = test.root / "project"
        graph = build_graph(
            {"units": [direct, indirect], "functions": [], "edges": [], "indirect_sites": []},
            project,
            {"target": project / "target"},
            set(),
        )
        caller = test.identifiers["entry"]
        baseline = test.stage1
        baseline["graph"] = graph
        baseline["scope"] = compute_scope(graph, [caller])
        initial = WorkGraph(baseline, materials, {})
        initial_kinds = [call["kind"] for call in initial.calls.values()]
        assert initial_kinds == ["internal", "unresolved"], initial_kinds
        assert [gap["reason"] for gap in initial.coverage_gaps] == ["unresolved_indirect_call"]
        task = test.task(initial.outgoing[caller])

        requests = []
        def factory(*args):
            requests.append(args)
            raise AssertionError("an unresolved target should need edge evidence")

        with patch("stage2.discovery.source_syntax", return_value=([[2, 20, "helper"]], [])):
            result = discover(task, graph["nodes"], materials, factory, "", 5)
        assert not requests
        final = WorkGraph(baseline, materials, {caller: result})
        final_kinds = [call["kind"] for call in final.calls.values()]
        assert final_kinds == ["internal"], final_kinds
        assert not final.coverage_gaps
        print(f"Mixed translation units: {initial_kinds} became {final_kinds}; one unresolved gap vanished.")
    finally:
        test.doCleanups()


def malformed_coverage():
    test = PipelineTests()
    test.setUp()
    try:
        test.define("entry", ["int entry(void) { return 1; }"])
        test.snapshot()
        calls = []

        def factory(role, ident):
            def model(messages, *, timeout):
                calls.append(role)
                if len(calls) == 1:
                    return finish({"function_coverage": ["complete"]})
                return test.factory(role, ident)(messages, timeout=timeout)
            return model

        try:
            run(stage1_result=test.stage1, output=test.output, model_factory=factory, workers=1)
        except AttributeError as exc:
            state = json.loads((test.output / "stage2.json").read_text())
            assert calls == ["edge"], calls
            assert state["run"]["phase"] == "discovery"
            print(f"Malformed coverage: {exc}; {len(calls)} request and checkpoint still in discovery.")
        else:
            raise AssertionError("expected the malformed coverage report to abort")
    finally:
        test.doCleanups()


if __name__ == "__main__":
    mixed_translation_units()
    malformed_coverage()
