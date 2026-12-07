"""Exercise batch role contracts through the model exchange."""
from collections import defaultdict
import json
from types import SimpleNamespace
import unittest

from stage2.inputs import Materials, digest
from stage2.roles import execute_batch
from stage2.exchange import ExchangeFailure


BODY = {"signature": "int f(void)", "pre_condition": "valid input", "post_condition": "stable result"}
TERMS = {"condition": "normal path", "available": "valid input", "needed": "stable result"}
BUILTIN = {"rules": {"published": {"requires": "valid input"}}, "calls": {}, "gaps": []}


def result(report):
    return json.dumps({"tool": "finish", "report": {"results": report}})


class RoleTests(unittest.TestCase):
    def setUp(self):
        self.edges = {"ab": ("a", "b"), "ab2": ("a", "b"), "ba": ("b", "a"), "bc": ("b", "c")}
        self.graph = SimpleNamespace(nodes={}, outgoing=defaultdict(dict), incoming=defaultdict(dict))
        self.materials = materials = Materials.__new__(Materials)
        materials.stage1 = {"configuration": "fixture"}
        materials.sources, materials.contracts = {"target": "target"}, {}
        materials.cache, materials.paths, materials.digests = {}, {}, {}
        materials.compile_args, materials.compile_files = {}, {}
        materials.top_level = ["requirements/0/entry.md"]
        self.add_material(materials.top_level[0], ["Shared objective."])
        for ident in ("a", "b", "c"):
            path = f"{ident}.c"
            text = [f"int {ident}(void) {{ return 1; }}"]
            if ident == "a":
                text = ["/*" + ("x" * 150000) + "*/", *text]
            alias = materials.alias("target", path)
            self.add_material(alias, text)
            units = [{"library": "target", "path": f"unit-{index}.c"} for index in range(5)]
            self.graph.nodes[ident] = {"id": ident, "name": ident, "library": "target", "type": "int(void)",
                                      "source": {"path": path, "line": 1, "end_line": len(text)},
                                      "translation_units": units}
        self.expanded_arg = "-DREALLY_LONG=" + ("x" * 350)
        for index in range(5):
            unit = f"project/target/unit-{index}.c"
            materials.compile_args[unit] = ["clang", f"-DMODE={index}", *([self.expanded_arg] * 51)]
        for key, (caller, callee) in self.edges.items():
            row = {"caller": caller, "callee": callee, "kind": "internal", "detail": {},
                   "location": {"path": f"project/target/{caller}.c", "line": 1, "column": 1}}
            self.graph.outgoing[caller][key] = self.graph.incoming[callee][key] = row
        self.records = {ident: {"discovery": {}} for ident in self.graph.nodes}

    def add_material(self, alias, lines):
        self.materials.paths[alias] = alias
        self.materials.cache[alias] = lines
        self.materials.digests[alias] = digest(lines)

    def run_tasks(self, tasks, model, role):
        def factory(actual, ident):
            self.assertEqual((actual, ident), (role, tasks[0]["function_id"]))
            return model

        return execute_batch(tasks, self.graph, self.records, self.materials,
                             {task["function_id"]: BUILTIN for task in tasks}, factory, timeout=5, max_chars=10)

    def test_batch_enforces_tags_and_keeps_shared_and_large_materials(self):
        task = {"kind": "write", "tag": "initial", "component_members": ["a", "b"]}
        target = "project/target/extra.h"
        self.add_material(target, ["x" * 400] * 260)
        done = {ident: {"tag": "initial", "spec": BODY,
                        "supplies": [{"call_ids": [key], **TERMS} for key in self.graph.outgoing[ident]]}
                for ident in ("a", "b")}

        def model(messages, *, timeout):
            packet = json.loads(messages[1]["content"])
            self.assertEqual(len(packet["top_level"]), 1)
            self.assertEqual(packet["builtin_rules"], BUILTIN["rules"])
            self.assertEqual(len(packet["compile_profiles"]), 5)
            self.assertTrue(all(len(args) == 53 and args[-1] == self.expanded_arg
                                for args in packet["compile_profiles"].values()))
            for local in packet["tasks"]:
                self.assertNotIn("top_level", local)
                self.assertNotIn("rules", local["builtins"])
                self.assertTrue(all("arguments" not in p for p in local["compile_arguments"]["profiles"]))
            source = packet["tasks"][0]["source"]
            self.assertGreater(len(source["text"]), 150000)
            self.assertEqual(source["end"], 2)
            if len(messages) == 2:
                return result({**done, "b": {**done["b"], "tag": "own_spec"}})
            if len(messages) == 4:
                self.assertIn("tag", json.loads(messages[-1]["content"])["error"])
                return json.dumps({"tool": "read", "path": target, "start": 1, "end": 260})
            excerpt = json.loads(messages[-1]["content"])
            self.assertEqual(excerpt["end"], 260)
            self.assertGreater(len(excerpt["text"]), 100000)
            return result(done)

        outcome = self.run_tasks([{**task, "function_id": ident} for ident in ("a", "b")], model, "write")
        self.assertEqual(outcome["values"]["a"]["supplies"], [{"call_ids": ["ab", "ab2"], **TERMS}])
        self.assertEqual(len(outcome["values"]["b"]["supplies"]), 2)
        self.assertEqual(outcome["values"]["b"]["evidence"], [
            {"path": "project/target/b.c", "start": 1, "end": 1},
        ])
        self.assertIn(target, outcome["consulted_materials"])

    def test_review_minimal_protocol_and_writer_material_replay_without_reads(self):
        header = "project/target/math.h"
        self.add_material(header, ["#define MUL(a,b) ((a)*(b))"])
        ref = {"path": header, "start": 1, "end": 1, "sha256": self.materials.digests[header]}
        self.records["a"].update(spec=BODY, supplies=[{"call_ids": ["ab", "ab2"], **TERMS}])
        self.records["b"].update(spec=BODY, supplies=[{"call_ids": ["bc"], **TERMS}], material_references=[ref])
        task = {"function_id": "b", "kind": "review", "tag": "initial"}
        def model(messages, *, timeout):
            packet = json.loads(messages[1]["content"])
            self.assertEqual(packet["shared_source_materials"][0]["text"], "#define MUL(a,b) ((a)*(b))")
            self.assertNotIn("可用工具 read", messages[0]["content"])
            return result({"b": {"tag": "initial", "status": "approved"}})
        outcome = self.run_tasks([task], model, "review")
        self.assertEqual(outcome["values"]["b"]["status"], "approved")
        self.assertIn(ref, outcome["review_inputs"]["b"]["material_references"])

    def test_partial_batch_reads_keep_both_successes(self):
        first = "project/target/first.h"
        last = "project/target/last.h"
        self.add_material(first, ["first"])
        self.add_material(last, ["last"])
        def model(messages, *, timeout):
            if len(messages) == 2:
                return json.dumps({"tool": "batch", "actions": [
                    {"tool": "read", "path": first}, {"tool": "read", "path": "absent.h"},
                    {"tool": "read", "path": last}]})
            rows = json.loads(messages[-1]["content"])
            self.assertEqual(rows[0]["result"]["text"], "first")
            self.assertEqual(rows[2]["result"]["text"], "last")
            self.assertEqual(rows[1]["request"]["path"], "absent.h")
            self.assertIn("absent.h", rows[1]["error"])
            return result({"c": {"tag": "initial", "spec": BODY, "supplies": []}})
        outcome = self.run_tasks([{"function_id": "c", "kind": "write"}], model, "write")
        self.assertIn(first, outcome["consulted_materials"])
        self.assertIn(last, outcome["consulted_materials"])

    def test_review_independent_validation_and_durable_callbacks(self):
        for ident in ("a", "b", "c"):
            self.records[ident].update(spec=BODY, supplies=[])
        tasks = [{"function_id": ident, "kind": "review"} for ident in ("a", "b", "c")]
        received = []
        rounds = []
        def model(messages, *, timeout):
            rounds.append(1)
            if len(rounds) == 1:
                return result({"a": {"tag": "initial", "status": "approved"},
                               "b": {"tag": "initial", "status": "conditional", "reason": "storage unknown"},
                               "c": {"tag": "initial", "status": "approved", "assumptions": []}})
            self.assertEqual(received[0]["values"].keys(), {"a", "b"})
            self.assertEqual(json.loads(messages[-1]["content"])["pending"], ["c"])
            return result({"c": {"tag": "initial", "status": "approved", "local": {}}})
        outcome = execute_batch(tasks, self.graph, self.records, self.materials,
                                {ident: BUILTIN for ident in ("a", "b", "c")}, lambda *_: model,
                                timeout=5, on_partial=received.append)
        self.assertEqual(outcome["values"].keys(), {"a", "b"})
        self.assertEqual(outcome["format_errors"]["c"]["attempts"], 3)
        self.assertEqual(len(rounds), 3)
        self.assertEqual([row["format_errors"]["c"]["attempts"] for row in received], [1, 2, 3])

    def test_minimal_upstream_feedback_retains_source(self):
        self.records["a"].update(spec=BODY, supplies=[{"call_ids": ["ab", "ab2"], **TERMS}])
        self.records["b"].update(spec=BODY, supplies=[])
        for status in ("revise", "conditional"):
            def model(messages, *, timeout):
                return result({"b": {"tag": "initial", "status": status, "reason": "Does A provide storage?",
                                     "feedback": [{"kind": "upstream", "target_function_id": "a", "call_ids": ["ab2"]}]}})
            outcome = self.run_tasks([{"function_id": "b", "kind": "review"}], model, "review")
            feedback = outcome["values"]["b"]["feedback"][0]
            self.assertEqual(feedback["source_function_id"], "b")
            self.assertEqual(feedback["target_function_id"], "a")
            self.assertEqual(feedback["call_ids"], ["ab2"])

    def test_per_function_references_exclude_other_initial_bodies(self):
        captured = []
        tasks = [{"function_id": ident, "kind": "write"} for ident in ("a", "b")]
        def model(messages, *, timeout):
            return result({ident: {"tag": "initial", "spec": BODY, "supplies": [
                {"call_ids": [key], **TERMS} for key in self.graph.outgoing[ident]]} for ident in ("a", "b")})
        outcome = execute_batch(tasks, self.graph, self.records, self.materials,
                                {ident: BUILTIN for ident in ("a", "b")}, lambda *_: model,
                                timeout=5, on_partial=captured.append)
        refs = outcome["material_references_by_function"]
        self.assertNotIn("project/target/b.c", {row["path"] for row in refs["a"]})
        self.assertNotIn("project/target/a.c", {row["path"] for row in refs["b"]})

    def test_saved_attempt_offsets_pause_only_invalid_function(self):
        self.records["c"].update(spec=BODY, supplies=[])
        tasks = [{"function_id": "c", "kind": "review"}]
        captured = []
        def model(messages, *, timeout):
            return result({"c": {"tag": "wrong", "status": "approved"}})
        outcome = execute_batch(tasks, self.graph, self.records, self.materials, {"c": BUILTIN},
                                lambda *_: model, timeout=5, submission_errors={"c": 2}, on_partial=captured.append)
        self.assertEqual(outcome["format_errors"]["c"]["attempts"], 3)
        self.assertEqual(len(captured), 1)

    def test_runtime_failure_categories_are_distinct(self):
        task = {"function_id": "c", "kind": "write"}
        for error, category in ((RuntimeError("service unavailable"), "model_request_failure"),
                                (TimeoutError("deadline"), "timeout")):
            def model(messages, *, timeout):
                raise error
            with self.assertRaises(ExchangeFailure) as caught:
                self.run_tasks([task], model, "write")
            self.assertEqual(caught.exception.kind, category)
        def malformed(messages, *, timeout):
            return '[]'
        with self.assertRaises(ExchangeFailure) as caught:
            self.run_tasks([task], malformed, "write")
        self.assertEqual(caught.exception.kind, "submission_format")
        self.assertIn("JSON action", str(caught.exception))

    def test_old_single_review_envelope_is_attributed_to_function_field(self):
        self.records["c"].update(spec=BODY, supplies=[])
        def model(messages, *, timeout):
            return json.dumps({"tool": "finish", "report": {"status": "approved", "reason": "holds"}})
        outcome = self.run_tasks([{"function_id": "c", "kind": "review"}], model, "review")
        error = outcome["format_errors"]["c"]
        self.assertEqual(error["attempts"], 3)
        self.assertIn("c: report.results", error["error"])

    def test_search_lines_and_compilation_context_replay_in_review(self):
        header = "project/target/helper.h"
        self.add_material(header, ["int helper(void) { return 1; }"])
        def writer(messages, *, timeout):
            if len(messages) == 2:
                return json.dumps({"tool": "search", "path": header, "query": "return"})
            if len(messages) == 4:
                return json.dumps({"tool": "get_compilation_context", "path": "project/target/unit-0.c"})
            return result({"c": {"tag": "initial", "spec": BODY, "supplies": []}})
        written = self.run_tasks([{"function_id": "c", "kind": "write"}], writer, "write")
        self.records["c"].update(spec=BODY, supplies=[],
                                 material_references=written["material_references_by_function"]["c"],
                                 compilation_contexts=written["compilation_contexts_by_function"]["c"])
        def reviewer(messages, *, timeout):
            packet = json.loads(messages[1]["content"])
            self.assertEqual(packet["shared_source_materials"][0]["path"], header)
            self.assertEqual(packet["compilation_contexts"][0]["response"]["arguments"][1], "-DMODE=0")
            return result({"c": {"tag": "initial", "status": "approved"}})
        outcome = self.run_tasks([{"function_id": "c", "kind": "review"}], reviewer, "review")
        self.assertEqual(outcome["telemetry"]["reads"], 0)

    def test_revisions_preserve_scope_and_acknowledge_separate_feedback(self):
        row = {"call_ids": ["ab", "ab2"], **TERMS}
        self.records["a"].update(spec=BODY, supplies=[row], common_needs=[])
        task = {"function_id": "a", "kind": "revise", "tag": "own_spec",
                "feedback": [{"feedback_id": "one", "source_function_id": "a"}]}

        def own_model(messages, *, timeout):
            if len(messages) == 2:
                return result({"a": {"tag": "own_spec", "spec": BODY, "supplies": [row]}})
            self.assertIn("only the spec", json.loads(messages[-1]["content"])["error"])
            return result({"a": {"tag": "own_spec", "spec": BODY}})

        self.assertNotIn("supplies", self.run_tasks([task], own_model, "write")["values"]["a"])
        task = {**task, "tag": "callee_question", "feedback": [
            {"feedback_id": "one", "source_function_id": "b"},
            {"feedback_id": "two", "source_function_id": "b"},
        ]}

        def answer_model(messages, *, timeout):
            self.assertEqual(json.loads(messages[1]["content"])["fixed_supplies"], [row])
            return result({"a": {"tag": "callee_question", "answers": {"two": "The caller does retain it."}}})

        outcome = self.run_tasks([task], answer_model, "write")["values"]["a"]
        self.assertEqual(outcome, {"tag": "callee_question", "spec": BODY,
                                   "answers": {"two": "The caller does retain it."}})


if __name__ == "__main__":
    unittest.main()
