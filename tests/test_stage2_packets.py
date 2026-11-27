"""First-packet and scoped exchange tests with deterministic model replies."""
import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from stage1.inputs import sha256
from stage2.exchange import BODY_REVIEWER, exchange, validate_requirement_revision, validate_scoped_draft, validate_scoped_review
from stage2.materials import Materials
from stage2.packets import build_packet, delivery_size
from stage2.schedule import digest


class StageTwoPacketTests(unittest.TestCase):
    def fixture(self, body):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        source = root / "project" / "target" / "library.c"
        source.parent.mkdir(parents=True)
        source.write_text(body, encoding="utf-8")
        count = len(body.splitlines())
        node = {"name": "caller", "type": "int (void)", "status": "definition", "library": "target",
                "source": {"path": "library.c", "line": 1, "end_line": count, "column": 1}}
        nodes = {"caller": node}
        stage1 = {"libraries": {"target": {"snapshot_root": "project/target"}}, "graph": {"nodes": nodes},
                  "provenance": {"snapshot_files": [{"path": "target/library.c", "sha256": sha256(source)}]}}
        materials = Materials(root / "stage1.json", stage1, (), None, root / "output")
        self.path = "project/target/library.c"
        self.nodes = nodes
        self.materials = materials
        self.task = {"members": ["caller"], "functions": nodes, "incoming": {}, "outgoing": {}, "upstream": {}}

    def test_writer_receives_configured_macro_and_definition_without_another_turn(self):
        import subprocess
        from unittest.mock import patch
        from stage2 import call_syntax
        compiler = Path("/usr/bin/clang")
        if not compiler.exists():
            self.skipTest("requires Clang")
        self.fixture('#include "cfg.h"\nint caller(void) {\n MAY_FAIL();\n return 1;\n}\n')
        src = self.materials.paths[self.path]
        header = src.with_name("cfg.h")
        header.write_text("#if MODE\n#define MAY_FAIL() return -1\n#else\n#define MAY_FAIL()\n#endif\n")
        self.materials.add("project/target/cfg.h", header)
        self.task["kind"] = "generate"
        self.materials.compiler_info["clang_version"] = subprocess.check_output(
            [compiler, "--version"], text=True).splitlines()[0]
        self.nodes["caller"]["source"]["line"] = 2
        for mode, expected in [(0, ";"), (1, "return -1;")]:
            self.materials.compile_units[self.path] = {
                "arguments": [str(compiler), f"-DMODE={mode}", "-c", str(src)],
                "file": str(src), "directory": str(src.parent)}
            with patch.object(call_syntax, "run_preprocessor", wraps=call_syntax.run_preprocessor) as runner:
                for _ in range(2):
                    packet = self.packet(self.materials.reader(), role="write")
                    rows = packet["writing_source"]["fragments"]
                    self.assertIn(expected, [row.get("expanded_line") for row in rows])
                    self.assertTrue(any(row.get("candidate") == "MAY_FAIL" and row["conditions"] for row in rows))
                self.assertEqual(runner.call_count, 1)
        self.assertNotIn("writing_source", self.packet(self.materials.reader(), role="review"))
        self.materials.compile_units[self.path]["arguments"].insert(1, "-unsupported")
        rows = self.packet(self.materials.reader(), role="write")["writing_source"]["fragments"]
        self.assertIn("unsupported", rows[0]["unknown"])
        self.assertFalse(any("expanded_line" in row for row in rows))
        args = self.materials.compile_units[self.path]["arguments"]
        args[1:2] = ["-include", "missing-config.h"]
        rows = self.packet(self.materials.reader(), role="write")["writing_source"]["fragments"]
        self.assertIn("missing-config.h", rows[0]["unknown"])

    def test_local_body_review_supplies_registration_and_bounds_supplemental_reads(self):
        self.fixture("static int mode;\nvoid configure(int x) { mode = x; }\n"
                     "int caller(void) { return mode; }\n" + "/* caller example */\n" * 20)
        self.nodes["caller"]["source"].update(line=3, end_line=3)
        self.task.update(kind="review_body", upstream={"parent": {"call_requirements":[{"needed":"valid result"}]},
                                                      "unreviewed":None},
                         incoming={"example":self.call(12)})
        reader = self.materials.reader()
        packet = self.packet(reader, budget=30000, role="review", prompt=BODY_REVIEWER, audit={},
                             extra={"binding_refs":[self.cite(1,2), self.cite(1,2)]})
        self.assertEqual(packet["caller_context"], [])
        self.assertEqual(set(packet["task"]["upstream"]), {"parent"})
        self.assertIn("configured_source", packet)
        ref, = packet["binding_sources"]
        self.assertIn("void configure", ref["text"])
        reader.check_citation(self.cite(1,2))
        with self.assertRaisesRegex(ValueError,"was not delivered"):
            reader.check_citation(self.cite(12,12))
        action = {"tool":"read","path":self.path,"start":1,"count":1}
        self.assertIsNone(reader.execute(action)["next_action"])
        continuation = reader.execute({**action, "end":2})["next_action"]
        self.assertEqual((continuation["start"], continuation["end"]), (2,2))
        for query in ({"tool":"search","path":".","query":"callee"}, {"tool":"list","path":"."},
                      {**action,"start":8}, {**action,"end":12}):
            self.assertIn("error", reader.execute(query))
            response = reader.execute({"tool":"batch","actions":[query]})
            self.assertIn("error", response["results"][0]["result"])
        self.assertIsNone(self.materials.reader().execute(action)["next_action"])

    def test_read_count_bounds_all_pages_and_citations(self):
        self.fixture(("/* " + "x" * 100 + " */\n") * 100)
        action = {"tool": "read", "path": self.path, "start": 15, "count": 65}
        reader = self.materials.reader()
        result = reader.execute(action)
        self.assertEqual((result["start"], result["end"]), (15, 79))
        self.assertFalse(result["truncated"])
        self.assertIsNone(result["next_action"])

        reader = self.materials.reader()
        reader.delivery_budget = 1600
        cursor = action
        expected = 15
        while cursor:
            page = reader.execute(cursor)
            self.assertEqual(page["start"], expected)
            self.assertGreaterEqual(page["end"], expected)
            expected = page["end"] + 1
            cursor = page["next_action"]
            self.assertEqual(page["truncated"], expected <= 79)
            if cursor:
                self.assertEqual((cursor["start"], cursor["end"]), (expected, 79))
        self.assertEqual(expected, 80)
        reader.check_citation(self.cite(15, 79))
        with self.assertRaisesRegex(ValueError, "was not delivered"):
            reader.check_citation(self.cite(80, 80))

    def test_initial_review_draft_citations_do_not_expand_source_scope(self):
        self.fixture("void callee(void) {}\nvoid caller(void) { callee(); }")
        self.nodes["caller"]["source"]["line"] = 2
        self.task.update(kind="review_body")
        draft = {"evidence":[self.cite(1,1), self.cite(2,2)], "cases":[{"name":"normal"}]}
        reader = self.materials.reader()
        packet = self.packet(reader, budget=30000, role="review", prompt=BODY_REVIEWER, audit={},
                             extra={"drafts":{"caller":draft}})
        self.assertEqual([r["start"] for r in packet["cited_sources"]], [2])
        self.assertIn("error", reader.execute({"tool":"read","path":self.path,"start":1,"count":1}))
        status = {"function_id":"caller","status":"approved","reason":"local use follows from demand",
                  "open_obligations":[]}
        report = {"functions":[status], "call_checks":[], "edge_reviews":[]}
        validate_scoped_review(report, self.task, {"caller":draft}, {}, reader)
        with self.assertRaisesRegex(ValueError,"was not delivered"):
            validate_scoped_review({**report,"functions":[{**status,"evidence":[self.cite(1,1)]}]},
                                   self.task, {"caller":draft}, {}, reader)

    def call(self, line):
        return {"caller": "caller", "callee": "callee", "kind": "internal",
                "location": {"path": self.path, "line": line, "column": 4}}

    def audit(self, line, ensure):
        return {"call": self.call(line), "requirement": {"needed": "initialized"}, "incomplete": False,
                "callee_cases": [{"name": "normal", "with": "empty", "require": "valid",
                                  "ensure": ensure}], "prior_calls": {}}

    def packet(self, reader, budget=12000, **kwargs):
        return build_packet(self.task, budget, materials=self.materials, reader=reader, nodes=self.nodes, **kwargs)

    def cite(self, start, end):
        return {"path": self.path, "start": start, "end": end}

    def test_source_delivery_deduplicates_overlaps_and_records_evidence_per_role(self):
        self.fixture("int caller(void) {\n   first(); second();\n   return 1;\n}\n")
        audit = {key: self.audit(2, "callee initializes the destination") for key in ("first", "second")}
        self.task["outgoing"] = {key: row["call"] for key, row in audit.items()}
        evidence = self.cite(2, 2)
        writer = self.materials.reader()
        packet = self.packet(writer, audit=audit, extra={"drafts": {"caller": {"evidence": [evidence]}}})
        self.assertEqual(json.dumps(packet).count("first(); second();"), 1)
        self.assertEqual(json.dumps(packet).count("callee initializes the destination"), 1)
        self.assertTrue(packet["comparison_source"][0]["from_packet"])
        self.assertTrue(packet["cited_sources"][0]["from_packet"])
        self.assertEqual(writer.reads[self.path], [(1, 4, self.materials.digests[self.path])])
        writer.check_citation(evidence)
        with self.assertRaisesRegex(ValueError, "was not delivered"):
            self.materials.reader().check_citation(evidence)

    def test_edge_packet_keeps_graph_and_source_outside_the_contract_context(self):
        self.fixture("int caller(void) {\n   return callee();\n}\n")
        audit = {"edge": self.audit(2, "source-supported interface")}
        self.task.update(role="edge", outgoing={"edge": audit["edge"]["call"]},
                         upstream={"parent": {"cases": [{"ensure": "contract-review-only guarantee"}],
                                               "body_review": {"status": "approved"},
                                               "call_requirements": [{"call_id": "parent-call"}]}},
                         incoming={"parent-call": {**self.call(2), "caller": "parent", "callee": "caller"}})
        reader = self.materials.reader()
        edge_packet = self.packet(reader, audit=audit)
        self.assertEqual(list(edge_packet["task"]["outgoing"]), ["edge"])
        self.assertIn("text", edge_packet["source"]["caller"])
        self.assertNotIn("audit_calls", edge_packet)
        self.assertNotIn("upstream", edge_packet["task"])
        self.assertNotIn("get_contract_context", getattr(reader, "contract_actions", {}))
        writer_packet = self.packet(self.materials.reader(), role="write", audit=audit)
        self.assertEqual(writer_packet["task"]["upstream"], self.task["upstream"])
        self.assertEqual(list(writer_packet["audit_calls"]), ["edge"])

    def test_large_header_compilation_context_is_bounded_and_scoped(self):
        self.fixture("static inline int caller(void) { return 1; }\n")
        units = [{"library": "target", "path": f"src-{number:03d}.c"} for number in range(500)]
        self.nodes["caller"]["translation_units"] = units
        self.materials.compile_args = {
            self.materials.alias(unit["library"], unit["path"]):
                ["clang", "-DVALUE=" + str(number), "-f" + "long-flag" * 20, "-c", unit["path"]]
            for number, unit in enumerate(units)
        }
        last = self.materials.alias("target", units[-1]["path"])
        self.materials.compile_args[last].append("-DDETAIL=" + "abc" * 1000)
        reader = self.materials.reader()
        self.task["role"] = "edge"
        packet = self.packet(reader, budget=3000)
        self.assertLessEqual(delivery_size(packet), 3000)
        self.assertIn("text", packet["source"]["caller"])
        self.assertEqual(packet["compilation_context"]["unit_count"], 500)
        self.assertNotIn("translation_units", packet["task"]["functions"]["caller"])
        reader.delivery_budget = 900
        query = reader.contract_actions["get_compilation_context"]
        page = query(packet["compilation_context"]["next_action"])
        self.assertTrue(page["compile_arguments"] or page.get("fragment"))
        self.assertLessEqual(delivery_size(page), 900)
        action = {"tool": "get_compilation_context", "units": [last]}
        contents = []
        while action:
            page = query(action)
            self.assertLessEqual(delivery_size(page), 900)
            fragment = page["fragment"]
            self.assertEqual(fragment["unit"], last)
            self.assertEqual(fragment["start_char"], sum(map(len, contents)))
            contents.append(fragment["text"])
            action = page["next_action"]
        self.assertEqual(json.loads("".join(contents)), self.materials.compile_args[last])
        with self.assertRaisesRegex(ValueError, "translation units of this task"):
            query({"units": ["project/target/unrelated.c"]})

    def test_long_source_has_bounded_first_delivery_and_resumable_ranges(self):
        self.fixture("int caller(void) {\n" + "  /* " + "x" * 50 + " */\n" + "  return 1;\n" * 500 + "}\n")
        writer = self.materials.reader()
        packet = self.packet(writer, budget=2500)
        self.assertLessEqual(delivery_size(packet), 2500)
        interval = packet["source"]["caller"]
        self.assertTrue(interval["truncated"])
        action = interval["next_action"]
        requested = action["start"]
        with self.assertRaisesRegex(ValueError, "was not delivered"):
            writer.check_citation(self.cite(requested, requested))
        result = writer.execute(action)
        writer.check_citation(self.cite(1, result["end"]))
        with self.assertRaisesRegex(ValueError, "was not delivered"):
            writer.check_citation(self.cite(result["end"] + 1, result["end"] + 1))

    def test_single_long_line_cannot_be_cited_until_all_parts_are_read(self):
        self.fixture("int caller(void) { /*" + "x" * 27000 + "*/ return 0; }\n")
        reader = self.materials.reader()
        action = self.packet(reader, budget=1600)["source"]["caller"]["next_action"]
        first = reader.execute(action)
        self.assertFalse(first["partial_line"]["line_complete"])
        with self.assertRaisesRegex(ValueError, "was not delivered"):
            reader.check_citation(self.cite(1, 1))
        second = reader.execute(first["next_action"])
        self.assertTrue(second["partial_line"]["line_complete"])
        reader.check_citation(self.cite(1, 1))

    def test_long_batch_reads_deliver_bounded_pages_with_independent_continuations(self):
        self.fixture("a" * 5800 + "\n" + "b" * 5800 + "\n")
        reader = self.materials.reader()
        reader.delivery_budget = 9000
        response = reader.execute({"tool": "batch", "actions": [
            {"tool": "read", "path": self.path, "start": line, "end": line}
            for line in (1, 2)]})
        self.assertLessEqual(delivery_size(response), reader.delivery_budget)
        for line, entry in enumerate(response["results"], 1):
            first = entry["result"]
            self.assertEqual(first["partial_line"]["line"], line)
            self.assertFalse(first["partial_line"]["line_complete"])
            with self.assertRaisesRegex(ValueError, "was not delivered"):
                reader.check_citation(self.cite(line, line))
            follow = reader.execute(first["next_action"])
            self.assertTrue(follow["partial_line"]["line_complete"])
            reader.check_citation(self.cite(line, line))

    def test_batch_contract_context_freezes_terms_and_limits_call_ids(self):
        self.fixture("int caller(void) {\n   first();\n   second(); third();\n   return 1;\n}\n")
        first = self.audit(2, "initialized value")
        second = self.audit(3, "current value")
        third = self.audit(3, "current value")
        provider = {"call": first["call"], "cases": first["callee_cases"]}
        second["prior_calls"] = third["prior_calls"] = {"first": provider}
        audit = {"second": second, "third": third}
        reader = self.materials.reader()
        self.packet(reader, audit=audit)
        context = reader.scoped_contract_context
        old = copy.deepcopy(second)
        second["callee_cases"][0]["ensure"] = "different version"
        result = context.get_contract_context(["second", "third"], "check exact input and output terms")
        self.assertEqual(result["calls"]["second"]["callee_cases"][0]["ensure"], "current value")
        self.assertEqual(result["calls"]["third"]["callee_contract_ref"],
                         result["calls"]["second"]["callee_contract_version"])
        self.assertEqual(list(result["prior_call_material"]), ["first"])
        self.assertTrue(context.delivered("calls", "second", old))
        self.assertFalse(context.delivered("calls", "second", second))
        reader.check_citation(self.cite(2, 3))
        for ids in (["first"], ["second", "invented"], ["second", "second"]):
            with self.assertRaisesRegex(ValueError, "distinct IDs"):
                context.get_contract_context(ids, "scope check")

    def test_scoped_edge_review_cannot_accept_undelivered_contract_terms(self):
        self.fixture("int caller(void) {\n   return callee();\n}\n")
        audit = {"edge": self.audit(2, "x" * 2800)}
        reader = self.materials.reader()
        packet = self.packet(reader, budget=2000, audit=audit)
        self.assertTrue(packet["audit_calls"]["edge"]["context_pending"])
        report = {"functions": [], "edge_reviews": [],
                  "call_checks": [{"call_id": "edge", "status": "compatible", "reason": "fixture"}]}
        with self.assertRaisesRegex(ValueError, "pinned context"):
            validate_scoped_review(report, {"members": []}, {}, audit, reader)
        reader.scoped_contract_context.get_contract_context(["edge"], "review the current guarantee")
        _, checks, _ = validate_scoped_review(report, {"members": []}, {}, audit, reader)
        self.assertEqual(checks["edge"]["status"], "compatible")

    def test_oversized_contract_record_can_be_read_in_pinned_fragments(self):
        self.fixture("int caller(void) {\n   return callee();\n}\n")
        ensure = "long exact guarantee " * 240
        audit = {"edge": self.audit(2, ensure)}
        reader = self.materials.reader()
        self.packet(reader, budget=1800, audit=audit)
        context = reader.scoped_contract_context
        reader.delivery_budget = 2000
        action = {"tool": "get_contract_context", "call_ids": ["edge"], "purpose": "inspect key guarantee"}
        pieces = []
        while action:
            self.assertFalse(context.delivered("calls", "edge", audit["edge"]))
            response = context.query(action)
            self.assertLessEqual(delivery_size(response), reader.delivery_budget)
            pieces.append(response["fragment"]["text"])
            action = response["next_action"]
        self.assertTrue(context.delivered("calls", "edge", audit["edge"]))
        self.assertEqual(json.loads("".join(pieces))["callee_cases"][0]["ensure"], ensure)

    def test_scoped_requirement_revision_limits_fields_and_citations(self):
        self.fixture("int caller(void) {\n   return callee();\n}\n")
        reader = self.materials.reader()
        self.packet(reader)
        original = {"call_id": "edge", "condition": "always", "available": "valid pointer", "needed": "zero"}
        draft = {"cases": [{"name": "success"}]}
        report = {"call_id": "edge", "status": "revise", "reason": "derive demand on reachable path",
                  "cases": ["success"], "evidence": [self.cite(2, 2)],
                  "requirement": {**original, "needed": "nonnegative"}}
        verify = lambda result: validate_requirement_revision(result, reader, call_id="edge",
                                                               original=original, draft=draft)
        self.assertEqual(verify(report), report)
        for extra in ({"cases": ["fabricated"]}, {"requirement": {**original, "call_id": "other"}},
                      {"requirement": original}, {"draft": draft}, {"evidence": [self.cite(4, 4)]}):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                verify({**report, **extra})

    def test_original_top_level_requirements_are_bound_to_each_revision_role(self):
        self.fixture("int caller(void) {\n   return callee();\n}\n")
        root = self.materials.root
        path = root / "requirements.md"
        path.write_text("The public callback registration guarantee applies.\n"
                        + "The configurable mode keeps its documented result.\n" * 70
                        + "The caller must register its callback before returning success.\n", encoding="utf-8")
        self.materials = Materials(root / "stage1.json", self.materials.stage1, (), None, root / "output",
                                   top_level_spec=path)
        self.task["kind"] = "revise_requirement"
        audit = {"edge": self.audit(2, "registration succeeds")}
        writer = self.materials.reader()
        packet = self.packet(writer, budget=3500, role="write", audit=audit)
        top, = packet["top_level_requirements"].values()
        exposed, = (part for part in top["segments"] if "text" in part)
        self.assertIn("public callback registration guarantee", exposed["text"])
        self.assertEqual(top["sha256"], sha256(path))
        self.assertTrue(top["truncated"])
        selected = {"call_id": "edge", "condition": "always", "available": "callback", "needed": "registration"}
        draft = {"cases": [{"name": "success"}]}
        report = {"call_id": "edge", "status": "retain", "reason": "the original guarantee applies",
                  "cases": ["success"], "evidence": [self.cite(2, 2)]}
        with self.assertRaisesRegex(ValueError, "remaining top-level requirements"):
            validate_requirement_revision(report, writer, call_id="edge", original=selected, draft=draft)
        follow = writer.execute(top["next_action"])
        self.assertIn("must register its callback", follow["lines"][-1]["text"])
        validate_requirement_revision(report, writer, call_id="edge", original=selected, draft=draft)
        reviewer = self.materials.reader()
        review_packet = self.packet(reviewer, budget=3500, role="review", audit=audit)
        self.assertEqual(review_packet["top_level_requirements"][top["path"]]["sha256"], top["sha256"])
        with self.assertRaisesRegex(ValueError, "was not delivered"):
            reviewer.check_citation({"path": top["path"], "start": 1, "end": 72})

    def test_new_draft_and_conditional_approval_read_top_level_independently(self):
        self.fixture("int caller(void) { return 0; }\n")
        root = self.materials.root
        spec = root / "requirements.md"
        spec.write_text("Shared requirement.\n" * 160 + "Last requirement.\n", encoding="utf-8")
        self.materials = Materials(root / "stage1.json", self.materials.stage1, (), None, root / "output",
                                   top_level_spec=spec)
        draft = {"function_id": "caller", "purpose": "fixture", "symbols": "r",
                 "cases": [{"name": "case", "with": "empty", "require": "true", "ensure": "returns 0"}],
                 "assumptions": [], "uncovered": [], "evidence": [self.cite(1, 1)], "common_needs": [],
                 "call_requirements": []}
        writer = self.materials.reader()
        packet = self.packet(writer, budget=3200, role="write")
        top, = packet["top_level_requirements"].values()
        draft_report = {"functions": [draft], "edge_proposals": []}
        with self.assertRaisesRegex(ValueError, "remaining top-level requirements"):
            validate_scoped_draft(draft_report, writer, self.task, self.nodes, digest)
        writer.execute(top["next_action"])
        validate_scoped_draft(draft_report, writer, self.task, self.nodes, digest)

        reviewer = self.materials.reader()
        packet = self.packet(reviewer, budget=3200, role="review", extra={"drafts": {"caller": draft}})
        top, = packet["top_level_requirements"].values()
        body = {"function_id": "caller", "status": "conditional", "reason": "fixture",
                "open_obligations": [{"case": "case", "guarantee": "returns 0", "missing": "context"}]}
        review = {"functions": [body], "call_checks": [], "edge_reviews": []}
        with self.assertRaisesRegex(ValueError, "remaining top-level requirements"):
            validate_scoped_review(review, self.task, {"caller": draft}, {}, reviewer)
        blocked = {**review, "functions": [{**body, "status": "blocked"}]}
        validate_scoped_review(blocked, self.task, {"caller": draft}, {}, reviewer)
        reviewer.execute(top["next_action"])
        validate_scoped_review(review, self.task, {"caller": draft}, {}, reviewer)

    def test_prior_provider_needs_independent_review_outside_the_recursive_component(self):
        self.fixture("int caller(void) {\n   first();\n   return second();\n}\n")
        prior, current = self.audit(2, "initializes value"), self.audit(3, "returns initialized value")
        provider = {"call": prior["call"], "cases": prior["callee_cases"],
                    "body_review": {"status": "approved", "open_obligations": []}}
        current["prior_calls"] = {"prior": provider}
        audit = {"current": current}
        case = {"case": "normal", "entry": "resources hold", "exit": "result holds", "obligations": [],
                "providers": [{"call_id": "prior", "case": "normal", "guarantee": "initializes value"}],
                "evidence": [self.cite(2, 3)]}
        match = {"status": "unconditional", "cases": [case], "gaps": []}
        report = {"functions": [], "edge_reviews": [], "call_checks": [
            {"call_id": "current", "status": "compatible", "reason": "fixture", "local_match": match}]}

        reader = self.materials.reader()
        self.packet(reader, audit=audit)
        with self.assertRaisesRegex(ValueError, "compatible review"):
            validate_scoped_review(report, {"members": []}, {}, audit, reader)

        provider["call_review"] = {"status": "compatible", "reason": "independent review"}
        reader = self.materials.reader()
        self.packet(reader, audit=audit)
        with self.assertRaisesRegex(ValueError, "recursive component"):
            validate_scoped_review(report, {"members": [], "component_members": ["caller", "callee"]},
                                   {}, audit, reader)
        _, checks, _ = validate_scoped_review(report, {"members": []}, {}, audit, reader)
        self.assertEqual(checks["current"]["status"], "compatible")

    def test_exchange_cost_observations_for_simple_and_batch_queries(self):
        self.fixture("int caller(void) {\n   first(); second();\n   return 1;\n}\n")
        for query in (False, True):
            with self.subTest(query=query):
                reader = self.materials.reader()
                audit = {key: self.audit(2, "initialized value") for key in ("first", "second")}
                data = self.packet(reader, audit=audit)

                def model(messages, timeout):
                    if query and len(messages) == 2:
                        return json.dumps({"tool": "get_contract_context", "call_ids": ["first", "second"],
                                           "purpose": "inspect both paths"})
                    if query:
                        delivery = json.loads(messages[-1]["content"])
                        self.assertEqual(set(delivery["calls"]), {"first", "second"})
                    return json.dumps({"tool": "finish", "report": self.cite(2, 2)})

                exchange(model, "Read the current source.", {"guide": "", "data": data}, reader,
                         lambda report, source: source.check_citation(report), timeout=30, max_chars=30000)
                stats = reader.exchange_stats
                self.assertEqual(stats["outcome"], "finished")
                self.assertEqual(stats["rounds"], 1 + query)
                self.assertEqual(stats["extra_reads"], int(query))
                self.assertEqual(stats["first_packet_chars"], delivery_size(data))
                self.assertEqual(bool(stats["tool_result_chars"]), query)
                self.assertFalse(stats["truncated_deliveries"])
