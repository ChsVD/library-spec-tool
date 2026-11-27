"""Source-only binding acceptance, coverage and persistence regressions."""
import json
import unittest
from copy import deepcopy
import test_incremental_schedule as fixtures
from stage2.materials import Materials
from stage2.edge_trace import TraceIndex
from stage2.edge_discovery import TraceSession
from stage2.schedule import plan
from stage2.incremental_schedule import IncrementalSchedule, new_checkpoint
from stage2.pipeline import audit_calls


class SourceDiscoveryTests(unittest.TestCase):
    def setUp(self):
        self.fixture = fixtures.IncrementalScheduleTests()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)
        f = self.fixture
        f.function("entry", ["void entry(void (*cb)(void)) {", "    cb();", "}"])
        f.function("release", ["void release(void) {}"])
        f.function("other", ["void other(void) {}"])
        f.function("register", ["void reg(void) { entry(release); }"])
        f.prepare()
        self.stage1 = json.loads(f.stage1.read_text())
        self.stage1["provenance"].pop("raw_graph")
        self.materials = Materials(f.stage1, self.stage1, [], None, f.output)
        self.index = TraceIndex(self.materials, self.stage1)
        self.reader = self.materials.reader()
        self.refs = {}
        for name in ("entry", "release", "other", "register"):
            node = f.graph["nodes"][name]
            ref = {"path": "project/target/" + name + ".c", "start": 1, "end": node["source"]["end_line"]}
            self.reader.excerpt(**ref)
            self.refs[name] = ref
        self.loc = {"path": "project/target/entry.c", "line": 2, "column": 5}
        self.session = TraceSession(self.index, self.reader, "entry", {})

    def report(self, status="partial"):
        refs = [self.refs[n] for n in ("entry", "release", "register")]
        return {"bindings": [], "notes": [], "source_candidates": [{"location": self.loc,
            "callee": "release", "binding_kind": "indirect_bound", "condition": "registered release callback",
            "reason": "reg passes release into entry cb parameter", "evidence": refs,
            "binding_evidence": [self.refs["register"], self.refs["entry"]]}],
            "site_results": [{"location": self.loc, "status": status, "reason": "other callers not yet excluded",
                              "evidence": [self.refs["entry"], self.refs["register"]]}],
            "function_coverage": {"status": "complete", "reason": "one callback expression in full body",
                                  "evidence": [self.refs["entry"]]}}

    def test_single_and_partial_targets(self):
        partial = self.session.validate(self.report())
        self.assertEqual(len(partial["proposals"]), 1)
        self.assertEqual(partial["gaps"][0]["kind"], "unresolved")
        self.assertEqual(partial["material_warnings"], [{"reason": "missing_translation_unit_index"}])
        complete = self.session.validate(self.report("complete"))
        self.assertEqual(complete["gaps"], [])

    def test_definition_only_is_not_binding(self):
        report = self.report()
        report["source_candidates"][0]["binding_evidence"] = [self.refs["release"]]
        with self.assertRaisesRegex(ValueError, "insufficient"):
            self.session.validate(report)

    def test_missing_coverage_is_not_success(self):
        result = self.session.validate({"bindings": [], "notes": []})
        self.assertEqual(result["gaps"][0]["reason"], "function_coverage_unverified")
        self.assertNotEqual(result["gaps"][0]["reason"], self.index.index_gap)

    def test_saved_partial_and_duplicate_commit(self):
        result = self.session.validate(self.report())
        state = new_checkpoint(self.fixture.stage1, {})
        scheduler = IncrementalSchedule(self.stage1, self.materials, audit_calls,
                                        max_revisions=1, stop_after_functions=None)
        scheduler.commit_discovery(state, "entry", result)
        restored = json.loads(json.dumps(state))
        scheduler.commit_discovery(restored, "entry", result)
        self.assertEqual(len(restored["run"]["overlay"]), 1)
        self.assertEqual(len(restored["run"]["material_warnings"]), 1)
        site, = restored["run"]["discovery"]["entry"]["sites"].values()
        self.assertEqual(site["status"], "partial")
        calls = scheduler.planned(restored)[2]
        self.assertEqual([(c["caller"], c["callee"]) for c in calls.values()], [("entry", "release")])

    def test_complete_closes_matching_legacy_location_only(self):
        self.stage1["graph"]["analysis_gaps"] = [
            {"caller": "entry", "location": {**self.loc, "path": "entry.c"}, "reason": "unresolved"}]
        for status, expected in (("partial", 2), ("complete", 1)):
            result = self.session.validate(self.report(status))
            proposals = {"new": result["proposals"][0]}
            calls = plan(self.stage1, proposals, self.materials, {"entry": result})[2]
            self.assertEqual(len(calls), expected)

    def test_import_preserves_old_file_and_rechecks_coverage(self):
        f = self.fixture
        state = f.run_stage()
        state["checkpoint_version"] = 2
        state["run"]["rules_version"] = 3
        old = f.output / "stage2.json"
        old.write_text(json.dumps(state))
        before = old.read_bytes()
        f.output = f.root / "imported"
        f.events.clear()
        imported = f.run_stage(import_checkpoint=old)
        self.assertEqual(old.read_bytes(), before)
        self.assertEqual(imported["checkpoint_version"], 3)
        self.assertTrue(any(e[1] == "discover" for e in f.events))
        f.events.clear()
        self.assertEqual(f.run_stage(resume=True), imported)
        self.assertEqual(f.events, [])

    def test_partial_confirmation_of_two_possible_targets(self):
        # The second registration is visible but intentionally unconfirmed.
        report = self.report()
        report["site_results"][0]["reason"] = "release confirmed; another registration may supply other"
        result = self.session.validate(report)
        self.assertEqual([p["callee"] for p in result["proposals"]], ["release"])
        self.assertTrue(any("another registration" in g["reason"] for g in result["gaps"]))

    def test_unreported_target_completeness_remains_open(self):
        report = self.report()
        report["site_results"] = []
        result = self.session.validate(report)
        self.assertTrue(any(g["reason"] == "target_set_completeness_unverified" for g in result["gaps"]))

    def test_direct_name_mismatch_is_rejected(self):
        report = self.report()
        report["source_candidates"][0]["binding_kind"] = "direct"
        with self.assertRaisesRegex(ValueError, "call expression"):
            self.session.validate(report)

    def test_syntax_distinguishes_columns_and_callback_evidence(self):
        from stage2.call_syntax import file_syntax
        from stage1.inputs import sha256
        from types import SimpleNamespace
        alias = "project/test.c"
        path = self.fixture.root / "syntax.c"
        path.write_text("#define APPLY(x) x()\nvoid first(void);\nvoid run(void) { void (*cb)(void) = first; cb(); APPLY(cb); }\n")
        materials = SimpleNamespace(paths={alias:path}, digests={alias:sha256(path)})
        facts = file_syntax(materials, alias)
        if "unavailable" in facts:
            self.skipTest("requires graph Python environment")
        calls = [row for row in facts["calls"] if row[0] == 3]
        self.assertEqual([r[2] for r in calls], ["cb", "APPLY"])
        self.assertLess(calls[0][1], calls[1][1])
        self.assertIn([1,"preproc_function_def"],facts["hints"]["APPLY"])
        self.assertIn([3,"init_declarator"],facts["hints"]["cb"])
        self.assertIs(file_syntax(materials, alias), facts)

    def test_first_packet_explains_callback_registration_and_credits_only_delivered_lines(self):
        from stage2.edge_discovery import discover
        from stage2.call_syntax import file_syntax
        f = self.fixture
        for padding in (0, 24):
            with self.subTest(long_registration=bool(padding)):
                lines = ["typedef void (*callback)(void);", "static callback slot =", "    0;",
                         "int install(", "    callback supplied, int enabled) {",
                         "    if (!enabled) return 0;", *(["    /* unrelated */"] * padding),
                         "    if (supplied)", "        slot =", "            supplied;", "    return 1;", "}",
                         "void entry(void) {", "    if (slot) slot();", "}"]
                f.function("entry", lines)
                f.graph["nodes"]["entry"]["source"]["line"] = len(lines) - 2
                f.prepare()
                stage1 = json.loads(f.stage1.read_text())
                materials = Materials(f.stage1, stage1, [], None, f.output)
                materials.stage1 = stage1
                materials.configuration = stage1["configuration"]
                path = "project/target/entry.c"
                if "unavailable" in file_syntax(materials, path):
                    self.skipTest("requires graph Python environment")
                nodes = stage1["graph"]["nodes"]
                task = {"members":["entry"], "outgoing":{}, "functions":{"entry":nodes["entry"]}}
                def factory(role, ident):
                    def answer(messages, timeout):
                        self.assertEqual(len(messages), 2)
                        page = json.loads(messages[1]["content"])["call_syntax"]
                        row, = page["rows"]
                        excerpts = page["source"]
                        delivered = {n for ref in excerpts for n in range(ref["start"], ref["end"]+1)}
                        self.assertTrue({2, 3, 4, 5, 7+padding, 8+padding, 9+padding} <= delivered)
                        if padding:
                            self.assertNotIn(15, delivered)
                        else:
                            self.assertIn(6, delivered)
                        self.assertLess(max(delivered), len(lines)-2)
                        refs = [{k:v for k,v in ref.items() if k != "text"} for ref in excerpts]
                        report = {"bindings":[], "notes":[], "source_candidates":[],
                                  "site_results":[{"location":row["site"], "status":"unresolved",
                                                   "reason":"externally registered", "evidence":["body", *refs]}],
                                  "function_coverage":{"status":"complete", "reason":"one call", "evidence":["body"]}}
                        return json.dumps({"tool":"finish", "report":report})
                    return answer
                result = discover(task, nodes, materials, factory, "", 10, 50000)
                self.assertEqual(result["proposals"], [])
                self.assertEqual(result["telemetry"][0]["rounds"], 1)
                self.assertEqual(next(iter(result["sites"].values()))["status"], "unresolved")

    def test_last_query_can_be_used_in_final_submission(self):
        from stage2.exchange import exchange
        replies = iter([{"tool":"get_call_syntax"}]*10 + [{"tool":"finish","report":{"partial":True}}])
        self.reader.contract_actions = {"get_call_syntax": lambda _: {"evidence":"partial evidence"}}
        def model(messages, timeout):
            if len(messages) == 22:
                self.assertIn("partial evidence", messages[-1]["content"])
                self.assertIn("Submit finish now", messages[-1]["content"])
            return json.dumps(next(replies))
        result = exchange(model, "test", {"guide":"","data":{}}, self.reader,
                          lambda report, _:report, timeout=10, max_chars=30000, edge_timing=True)
        self.assertTrue(result["partial"])
        self.assertEqual(self.reader.exchange_stats["rounds"], 11)
        self.assertEqual(self.reader.exchange_stats["extra_reads"], 10)

    def test_confirming_one_callback_cannot_close_known_runtime_source(self):
        site = self.session.site_location(self.loc)
        gap = {"site_id":site, "kind":"runtime_source", "reason":"external setter"}
        with self.assertRaisesRegex(ValueError, "runtime callback"):
            self.session.validate_source_report(self.report("complete"), [], [gap])
        partial = self.session.validate_source_report(self.report("partial"), [], [gap])
        self.assertEqual([p["callee"] for p in partial["proposals"]], ["release"])
        self.assertIn(gap, partial["gaps"])

    def test_short_references_use_delivered_caller_source(self):
        from stage2.edge_discovery import discover
        self.materials.stage1 = self.stage1
        self.materials.configuration = self.stage1["configuration"]
        task = {"members":["entry"], "outgoing":{}, "functions":{"entry":self.index.nodes["entry"]}}
        def factory(role, ident):
            def answer(messages, timeout):
                packet = json.loads(messages[1]["content"])
                report = {"bindings":[], "notes":[], "function_coverage":{
                    "status":"complete", "reason":"body inspected", "evidence":["body"]}}
                if packet["call_syntax"]["rows"]:
                    report["site_results"] = [{"location":"c1", "status":"unresolved",
                        "reason":"caller supplies callback", "evidence":["L2"]}]
                return json.dumps({"tool":"finish","report":report})
            return answer
        result = discover(task, self.index.nodes, self.materials, factory, "", 10, 50000)
        self.assertEqual(result["function_coverage"]["evidence"], [self.refs["entry"]])
        for site in result["sites"].values():
            self.assertEqual(site["location"], self.loc)
            self.assertEqual(site["evidence"][0]["start"], 2)

    def test_unsupported_completion_keeps_other_binding(self):
        report = self.report()
        report["site_results"].append({"location":{**self.loc, "line":1}, "status":"complete",
            "reason":"agent claims accounted boundary", "evidence":[self.refs["entry"]]})
        result = self.session.validate(report)
        self.assertEqual([p["callee"] for p in result["proposals"]], ["release"])
        self.assertTrue(any(row["status"] == "unresolved" for row in result["sites"].values()))
        self.assertTrue(any("No confirmed target" in gap["reason"] for gap in result["gaps"]))

    def test_edge_search_crosses_empty_file_pages(self):
        from stage2.reader import Reader
        folder = self.fixture.root / "many"
        folder.mkdir()
        for i in range(205):
            (folder / f"{i:03}.h").write_text("needle" if i == 204 else "other")
        reader = Reader(folder)
        action = {"tool":"search","query":"needle"}
        self.assertEqual(reader.search(action)["next_offset"],100)
        reader.edge_search = True
        page = reader.search(action)
        self.assertEqual([row["path"] for row in page["matches"]], ["204.h"])
        self.assertIsNone(page["next_action"])

    def test_preprocessing_uses_configuration_and_preserves_nonempty_calls(self):
        from types import SimpleNamespace
        from pathlib import Path
        import subprocess
        from stage2.call_syntax import configured_expansions
        compiler = Path("/usr/bin/clang")
        if not compiler.exists():
            self.skipTest("requires Clang")
        root = self.fixture.root
        folder = root / "project" / "demo"
        folder.mkdir(parents=True)
        header = folder / "options.h"
        header.write_text("#if SWITCH\n#define STEP(x)\n#else\n#define STEP(x) handle(x)\n#endif\n")
        src = folder / "demo.c"
        src.write_text('#include "options.h"\nvoid f(void (*cb)(int)) {\n STEP(1);\n cb(1);\n STEP(2); cb(2);\n}\n')
        alias = "project/demo/demo.c"
        old = "/moved/project/demo/demo.c"
        calls = [(3,2,"STEP","identifier"),(4,2,"cb","identifier"),
                 (5,2,"STEP","identifier"),(5,11,"cb","identifier")]
        version = subprocess.check_output([compiler,"--version"],text=True).splitlines()[0]
        for enabled in (0, 1):
            unit = {"directory":"/moved/project/demo","file":old,
                    "arguments":[str(compiler),"-D",f"SWITCH={enabled}","-MD","-MF","should-not-exist.d","-c",old]}
            m = SimpleNamespace(compile_units={alias:unit},root=root,paths={alias:src},
                                compiler_info={"clang_version":version})
            expansions, status = configured_expansions(m,alias,calls)
            self.assertEqual(status,"available")
            first = expansions[3,2]
            self.assertEqual(first.get("empty_statement",False),bool(enabled))
            self.assertEqual(first["expanded_line"], ";" if enabled else "handle(1);")
            self.assertEqual(first["definition"]["path"],"project/demo/options.h")
            self.assertNotIn((4,2),expansions)
            self.assertFalse(expansions[5,2].get("empty_statement"))
            self.assertFalse((folder/"should-not-exist.d").exists())
        del m._configured_calls
        unit["arguments"].insert(1,"-unsupported")
        self.assertEqual(configured_expansions(m,alias,calls)[0],{})
