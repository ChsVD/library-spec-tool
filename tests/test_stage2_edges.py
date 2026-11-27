"""Stage-two callback evidence tests against the real pinned graph backend."""
from collections import Counter
from copy import deepcopy
import json
import os
from pathlib import Path
import tempfile
import unittest

from stage1.backend import BASE
from stage1.graph import compute_scope
from stage1.inputs import sha256
from stage1.pipeline import analyze, write_value_index
from stage2.edge_discovery import TraceSession
from stage2.edge_trace import TraceIndex
from stage2.materials import Materials
from stage2.schedule import plan


@unittest.skipUnless(os.environ.get("LST_RUN_GRAPH_TESTS") == "1", "requires pinned graph backend")
class EdgeDiscoveryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.target = self.root / "target"
        self.target.mkdir()

    def analyze(self, files, entries, *, reuse=False):
        units = []
        if reuse:
            ref = self.root / "reference"
            ref.mkdir()
            (ref / "ref.h").write_text("int library_cb(int);\n")
            reuse_file = self.root / "reuse.json"
            reuse_file.write_text(json.dumps([{"id": "ref", "root": "reference"}]))
        else:
            reuse_file = None
        for name, contents in files.items():
            file = self.target / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(contents)
            if file.suffix == ".c":
                units.append({"directory": str(self.target), "file": str(file),
                              "arguments": ["cc", "-I" + str(self.root / "reference"),
                                            "-DVALUE=5", "-c", str(file)]})
        database = self.root / "compile_commands.json"
        database.write_text(json.dumps(units))
        self.path = self.root / "stage1/stage1.json"
        self.stage1 = analyze(target=self.target, compile_commands=database,
                              output=self.path.parent, configuration="Linux x86_64 VALUE=5",
                              entries=entries, reuse_libraries=reuse_file,
                              deps_root=os.environ.get("LST_DEPS_ROOT", BASE))
        self.nodes = self.stage1["graph"]["nodes"]
        self.materials = Materials(self.path, self.stage1, (), None, self.root / "stage2")
        self.index = TraceIndex(self.materials, self.stage1)

    def ident(self, name, path=None):
        target, = (ident for ident, node in self.nodes.items() if node["name"] == name
                   and (path is None or path == node["source"]["path"]))
        return target

    def session(self, name, path=None):
        caller = self.ident(name, path)
        outgoing = plan(self.stage1, {}, self.materials)[3]
        return TraceSession(self.index, self.materials.reader(), caller, outgoing[caller])

    def analyze_separate_bindings(self, padding=""):
        self.analyze({
            "callbacks.h": "typedef int (*callback)(int);\nint dispatch(callback, int);\n",
            "dispatch.c": '#include "callbacks.h"\n'
                          "int dispatch(callback f, int x) { return f(x); }\n",
            "a.c": '#include "callbacks.h"\n'
                   "static int yes(int x) { return x + 1; }\n"
                   "int first(int x) { if (x) {\n"
                   f" return dispatch(yes, x);{padding}\n"
                   "} return 0; }\n",
            "b.c": '#include "callbacks.h"\n'
                   "static int no(int x) { return x - 1; }\n"
                   "int second(int x) { return dispatch(no, x); }\n",
        }, ["first", "second"])

    def load_raw(self):
        path = self.path.parent / self.stage1["provenance"]["value_flow_index"]
        with path.open(encoding="utf-8") as stream:
            return path, {**json.loads(stream.readline()), "units": [json.loads(line) for line in stream]}

    def use_raw(self, path, raw):
        write_value_index(path, raw["project"], raw["units"])
        self.stage1["provenance"]["value_flow_index_sha256"] = sha256(path)
        self.index = TraceIndex(self.materials, self.stage1)

    def test_missing_unreadable_or_changed_source_rejects_only_affected_binding(self):
        self.analyze_separate_bindings()
        alias = "project/lib-target/a.c"
        path = self.materials.paths[alias]
        original = path.read_bytes()
        for failure, contents in (("missing", None), ("invalid UTF-8", b"\xff"), ("changed", original + b"\n")):
            with self.subTest(failure=failure):
                path.write_bytes(original)
                session = self.session("dispatch")
                if failure == "changed":
                    session.reader.execute({"tool": "read", "path": alias})
                if contents is None:
                    path.unlink()
                else:
                    path.write_bytes(contents)
                page = session.trace_targets([])
                rows = {row.get("target_id"): row for row in page["results"]}
                bad, good = rows[self.ident("yes")], rows[self.ident("no")]
                self.assertTrue(good["proposable"])
                self.assertFalse(bad["proposable"])
                self.assertIn({"kind": "actual_to_formal", "field": "location",
                               "location": bad["chain"][1]["location"]}, bad["missing_evidence"])
                self.assertFalse(any(ref["path"] == alias for ref in bad["evidence"]))
                self.assertFalse(any(ref["path"] == alias for ref in page["source"]))
                with self.assertRaisesRegex(ValueError, "source-supported"):
                    session.validate({"bindings": [bad["trace_id"]], "notes": []})
                report = session.validate({"bindings": [good["trace_id"]], "notes": [
                    {"trace_id": bad["trace_id"], "reason": "Source could not be verified"}
                ]})
                proposal, = report["proposals"]
                self.assertEqual(proposal["callee"], self.ident("no"))
                gap = next(row for row in report["gaps"] if row["trace_id"] == bad["trace_id"])
                self.assertEqual(gap["reason"], "trace_source_unavailable")
                self.assertEqual(gap["note"], "Source could not be verified")

    def test_unmapped_required_locations_and_out_of_range_lines_are_gaps(self):
        self.analyze_separate_bindings()
        path, raw = self.load_raw()
        for field, expected, edit in (
            ("condition", ("condition", "location"), {"path": "/unlisted/branch.h"}),
            ("parameter", ("actual_to_formal", "parameter_location"), {"path": "/unlisted/arg.h"}),
            ("call", ("actual_to_formal", "location"), {"path": "/unlisted/call.h"}),
            ("spelling", ("call", "spelling"), {"path": "/unlisted/macro.h"}),
            ("out of range", ("condition", "location"), {"line": 1000}),
        ):
            with self.subTest(field=field):
                updated = deepcopy(raw)
                first = next(unit for unit in updated["units"] if unit["source"].endswith("/a.c"))
                dispatch = next(unit for unit in updated["units"] if unit["source"].endswith("/dispatch.c"))
                registration, = first["calls"]
                indirect, = dispatch["calls"]
                if field == "parameter":
                    parameter = next(slot for slot in dispatch["value_flow"]["slots"].values()
                                     if slot["kind"] == "parameter" and slot["name"] == "f")
                    loc = parameter["location"]
                elif field == "call":
                    loc = registration["location"]
                elif field == "spelling":
                    loc = indirect["spelling"]
                else:
                    loc = registration["conditions"][0]["location"]
                loc.update(edit)
                self.use_raw(path, updated)
                session = self.session("dispatch")
                bad = next(row for row in session.trace_targets([])["results"]
                           if row.get("target_id") == self.ident("yes"))
                self.assertFalse(bad["proposable"])
                self.assertIn(expected, [(row["kind"], row["field"]) for row in bad["missing_evidence"]])
                with self.assertRaisesRegex(ValueError, "source-supported"):
                    session.validate({"bindings": [bad["trace_id"]], "notes": []})

        indirect, = next(unit["calls"] for unit in raw["units"] if unit["source"].endswith("/dispatch.c"))
        indirect.pop("spelling")
        self.use_raw(path, raw)
        session = self.session("dispatch")
        results = session.trace_targets([])["results"]
        self.assertEqual({row.get("target_id") for row in results if row["proposable"]},
                         {self.ident("yes"), self.ident("no")})

    def test_long_source_paginates_without_delivery_credit_and_can_be_read_in_full(self):
        self.analyze_separate_bindings(padding=" /*" + ("long " * 6000) + "*/")
        session = self.session("dispatch")
        cursor = None
        rows = {}
        for _ in range(4):
            page = session.trace_targets([], cursor, budget=4500)
            rows.update((row.get("target_id"), row) for row in page["results"])
            cursor = page["next_cursor"]
            if cursor is None:
                break
        self.assertIsNone(cursor)
        bad, good = rows[self.ident("yes")], rows[self.ident("no")]
        self.assertEqual(bad["reason"], "trace_record_exceeds_budget")
        self.assertTrue(good["proposable"])
        long_line = next(ref for ref in bad["source_to_read"] if ref["path"].endswith("/a.c") and ref["start"] == 4)
        with self.assertRaises(ValueError):
            session.reader.check_citation(long_line)
        gaps = session.validate({"bindings": [good["trace_id"]], "notes": []})["gaps"]
        self.assertEqual(next(row["reason"] for row in gaps if row.get("trace_id") == bad["trace_id"]),
                         "trace_record_exceeds_budget")

        session.reader.delivery_budget = 7000
        part = session.reader.execute({"tool": "read", "count": 1, **long_line})
        self.assertFalse(part["partial_line"]["line_complete"])
        with self.assertRaisesRegex(ValueError, "source-supported"):
            session.validate({"bindings": [bad["trace_id"]], "notes": []})
        while part["next_action"]:
            part = session.reader.execute(part["next_action"])
        self.assertTrue(part["partial_line"]["line_complete"])
        session.reader.check_citation(long_line)
        rows = session.trace_targets([], budget=4500)["results"]
        recovered = next(row for row in rows if row.get("target_id") == self.ident("yes"))
        self.assertTrue(recovered["proposable"])
        result = session.validate({"bindings": [recovered["trace_id"]], "notes": []})
        proposal, = result["proposals"]
        self.assertEqual(proposal["callee"], self.ident("yes"))
        self.assertIn(long_line, proposal["evidence"])

    def test_g1_macro_calls_and_translation_unit_local_definitions(self):
        self.analyze({
            "outer.h": "#define WRAP(f, x) (f(f((x))))\n",
            "a.c": '#include "outer.h"\n'
                   'static int same(int x);\n'
                   'static inline int nested(int x) { return same(x); }\n'
                   'int entry(int x) { return WRAP(nested, x); }\n'
                   'static int same(int x) { return x + VALUE; }\n',
            "b.c": '#include "outer.h"\n'
                   'static int same(int x) { return x - VALUE; }\n'
                   'int other(int x) { return WRAP(same, x); }\n',
        }, ["entry", "other"])
        for caller, callee, path in (("entry", "nested", "a.c"), ("other", "same", "b.c")):
            with self.subTest(caller=caller):
                result = self.session(caller).trace_targets([])
                first, second = result["results"]
                self.assertEqual(first["target_id"], self.ident(callee, path))
                self.assertEqual(second["target_id"], first["target_id"])
                self.assertEqual(first["location"], second["location"])
                self.assertNotEqual(first["site_id"], second["site_id"])
                self.assertEqual(first["translation_unit"], f"project/lib-target/{path}")
                self.assertTrue(all(not trace["proposable"] for trace in (first, second)))
        bound, = self.session("nested").trace_targets([])["results"]
        self.assertEqual(bound["target_id"], self.ident("same", "a.c"))
        self.assertIn("-DVALUE=5", self.materials.compile_args["project/lib-target/a.c"])

    def test_g2_branch_registration_and_field_initializer_argument_flow(self):
        self.analyze({
            "callbacks.h": "typedef int (*callback)(int);\n"
                           "typedef struct { callback run; } table;\n",
            "callbacks.c": '#include "callbacks.h"\n'
                           'static int yes(int x) { return x + 1; }\n'
                           'static int no(int x) { return x - 1; }\n'
                           'int wrong(int x) { return x; }\n'
                           'static callback chosen;\n'
                           'static table ops = {.run = yes};\n'
                           'static void set(callback f) { chosen = f; }\n'
                           'static int dispatch(callback f, int x) { return f(x); }\n'
                           'static int dispatch_field(table *t, int x) { return t->run(x); }\n'
                           'static int dispatch_ordered(callback f, int x) { return f(x); }\n'
                           'int entry(int branch, int x) {\n'
                           ' if (branch) set(yes); else set(no);\n'
                           ' callback before = yes;\n'
                           ' int ret = dispatch_ordered(before, x);\n'
                           ' before = wrong;\n'
                           ' return dispatch(chosen, x) + dispatch_field(&ops, x) + ret;\n'
                           '}\n',
        }, ["entry"])
        session = self.session("dispatch")
        catalog = session.present_sites()
        site, = [row["site_id"] for row in catalog]
        first = session.trace_targets([site], budget=3800)
        if first["next_cursor"]:
            second = session.trace_targets([site], first["next_cursor"])
            rows = first["results"] + second["results"]
        else:
            rows = first["results"]
        bindings = {self.nodes[row["target_id"]]["name"]: row for row in rows if row.get("target_id")}
        self.assertEqual(set(bindings), {"yes", "no"})
        for symbol, positive in (("yes", True), ("no", False)):
            row = bindings[symbol]
            self.assertEqual([(cond["expression"], cond["value"]) for cond in row["conditions"]],
                             [("branch", positive)])
            self.assertEqual([step["kind"] for step in row["chain"]],
                             ["call", "actual_to_formal", "assignment", "actual_to_formal", "definition"])
            self.assertGreaterEqual(len(row["evidence"]), 4)
        accepted = session.validate({"bindings": [r["trace_id"] for r in bindings.values()], "notes": []})
        self.assertEqual({p["condition"] for p in accepted["proposals"]}, {"branch", "!(branch)"})
        with self.assertRaises(ValueError):
            session.validate({"bindings": ["trace-invented"], "notes": []})
        with self.assertRaises(ValueError):
            session.trace_targets(["site-invented"])
        field, = self.session("dispatch_field").trace_targets([])["results"]
        self.assertEqual(field["target_id"], self.ident("yes"))
        self.assertIn("initializer", [step["kind"] for step in field["chain"]])
        ordered, = self.session("dispatch_ordered").trace_targets([])["results"]
        self.assertEqual(ordered["target_id"], self.ident("yes"))

    def test_static_header_parameter_flow_stays_in_its_translation_unit(self):
        self.analyze({
            "dispatch.h": "typedef int (*callback)(int);\n"
                          "static inline int dispatch(callback f, int x) { return f(x); }\n",
            "a.c": '#include "dispatch.h"\n'
                   "static int same(int x) { return x + 1; }\n"
                   "int first(int x) { return dispatch(same, x); }\n",
            "b.c": '#include "dispatch.h"\n'
                   "static int same(int x) { return x - 1; }\n"
                   "int second(int x) { return dispatch(same, x); }\n",
        }, ["first", "second"])
        traces = self.session("dispatch").trace_targets([])["results"]
        self.assertEqual({(row["translation_unit"], row["target_id"]) for row in traces},
                         {(f"project/lib-target/{name}", self.ident("same", name)) for name in ("a.c", "b.c")})
        self.assertEqual(len({row["site_id"] for row in traces}), 1)

    def test_unconditional_assignment_removes_earlier_local_and_parameter_values(self):
        self.analyze({
            "entry.c": "typedef int (*callback)(int);\n"
                       "static int old(int x) { return x; }\n"
                       "static int optional(int x) { return x - 1; }\n"
                       "static int replacement(int x) { return x + 1; }\n"
                       "int dispatch(callback parameter, int x) {\n"
                       "  callback f = old;\n"
                       "  if (x) { f = optional; }\n"
                       "  f = replacement;\n"
                       "  parameter = replacement;\n"
                       "  if (x) { return f(x); }\n"
                       "  return parameter(x);\n"
                       "}\n"
                       "int entry(int x) { return dispatch(old, x); }\n",
        }, ["entry"])
        traces = self.session("dispatch").trace_targets([])["results"]
        self.assertEqual(len(traces), 2)
        self.assertEqual({row["target_id"] for row in traces}, {self.ident("replacement")})
        self.assertTrue(all(row["proposable"] for row in traces))

    def test_relocated_nested_project_directory_uses_index_snapshot_root(self):
        self.analyze({
            "project/entry.c": "int entry(void) { return 0; }\n",
        }, ["entry"])
        provenance = self.stage1["provenance"]
        index_path, raw = self.load_raw()
        current = raw["project"]
        archived = "/previous/run/project"
        with index_path.open(encoding="utf-8") as stream:
            moved = stream.read().replace(current + "/", archived + "/")
        index_path.write_text(moved.replace(json.dumps(current), json.dumps(archived)), encoding="utf-8")
        provenance["value_flow_index_sha256"] = sha256(index_path)
        self.index = TraceIndex(self.materials, self.stage1)
        session = self.session("entry")
        self.assertEqual(session.trace_targets([])["status"], "no_indexed_calls")
        self.assertEqual(session.coverage(), [])
        self.assertIn("project/lib-target/project/entry.c", self.index.units)
        self.assertIn("-DVALUE=5", self.materials.compile_args["project/lib-target/project/entry.c"])

    def test_legacy_raw_graph_with_or_without_value_flow(self):
        self.analyze({"entry.c": "int entry(void) { return 0; }\n"}, ["entry"])
        provenance = self.stage1["provenance"]
        provenance.pop("value_flow_index")
        self.index = TraceIndex(self.materials, self.stage1)
        self.assertIsNone(self.index.index_gap)

        path = self.path.parent / provenance["raw_graph"]
        raw = json.loads(path.read_text(encoding="utf-8"))
        for unit in raw["units"]:
            unit.pop("value_flow")
        path.write_text(json.dumps(raw), encoding="utf-8")
        provenance["raw_graph_sha256"] = sha256(path)
        self.index = TraceIndex(self.materials, self.stage1)
        session = self.session("entry")
        self.assertEqual(session.trace_targets([])["status"], "missing_value_flow_index")
        self.assertEqual(session.coverage(), [])
        self.assertEqual(session.index.index_gap, "missing_value_flow_index")

    def test_g3_runtime_missing_index_builtin_and_reuse_boundary(self):
        self.analyze({
            "entry.c": '#include "ref.h"\n'
                       'typedef int (*callback)(int);\n'
                       'static callback registered;\n'
                       'void set_external(callback f) { registered = f; }\n'
                       'int entry(int x) {\n'
                       ' return __builtin_expect(registered(x), 0) + library_cb(x);\n'
                       '}\n',
            "broken.c": '#ifdef __clang__\n#include "missing.h"\n#endif\n'
                        'int unavailable(void) { return 3; }\n',
        }, ["entry"], reuse=True)
        rows = self.session("entry").trace_targets([])["results"]
        self.assertEqual({row["kind"] for row in rows}, {"compiler_builtin", "reuse_boundary", "runtime_source"})
        external = next(row for row in rows if row["kind"] == "runtime_source")
        self.assertEqual(external["chain"][-1]["name"], "f")
        self.assertTrue(any(step["kind"] == "assignment" for step in external["chain"]))
        reuse = next(row for row in rows if row["kind"] == "reuse_boundary")
        self.assertEqual(reuse["library"], "ref")
        self.assertNotIn("library_cb", {self.nodes[i]["name"] for i in self.stage1["scope"]["function_ids"]})
        failed, = self.session("entry").coverage()
        self.assertEqual(failed["configuration"], "Linux x86_64 VALUE=5")
        self.assertEqual(failed["affected_units"][0]["path"], "project/lib-target/broken.c")
        self.stage1["provenance"].pop("raw_graph")
        self.stage1["provenance"].pop("value_flow_index")
        missing = TraceIndex(self.materials, self.stage1)
        missing_session = TraceSession(missing, self.materials.reader(), self.ident("entry"), {})
        self.assertEqual(missing_session.coverage(), [])
        self.assertEqual(missing_session.index.index_gap, "missing_translation_unit_index")
        self.assertEqual(missing_session.trace_targets([])["results"], [])

    def test_g4_first_visit_commit_resume_recursion_and_duplicate_reachability(self):
        from stage2.pipeline import run

        self.analyze({
            "entry.c": '#include "ref.h"\n'
                       "typedef int (*callback)(int);\n"
                       "static int recursive(int x);\n"
                       "static int leaf(int x) { return x + 2; }\n"
                       "static int left(int x) { callback f = x ? recursive : leaf; return f(x); }\n"
                       "static int right(int x) { callback f = x ? leaf : library_cb; return f(x); }\n"
                       "static int recursive(int x) { return x ? left(x - 1) : 0; }\n"
                       "int entry(int x) { return left(x) + right(x); }\n"
                       "int unknown(callback f, int x) { return f(x); }\n",
        }, ["entry", "unknown"], reuse=True)
        # The real backend already proposes some syntax candidates. Mask those
        # bindings so the test observes the first-visit expansion and SCC update.
        graph = self.stage1["graph"]
        graph["edges"] = {key: {**row, "callsites": [site for site in row["callsites"]
                                                  if site["kind"] == "direct"]}
                          for key, row in graph["edges"].items()}
        graph["edges"] = {key: row for key, row in graph["edges"].items() if row["callsites"]}
        self.stage1["scope"] = compute_scope(graph, ["entry", "unknown"])
        self.assertNotIn(self.ident("recursive"), self.stage1["scope"]["function_ids"])
        self.assertNotIn(self.ident("leaf"), self.stage1["scope"]["function_ids"])
        self.path.write_text(json.dumps(self.stage1))
        output = self.root / "stage2"
        interrupted = False
        edge_invocations = Counter()
        writes = set()

        def factory(role, ident):
            def model(messages, timeout):
                nonlocal interrupted
                data = json.loads(messages[1]["content"])
                task = data["task"]
                persisted = json.loads((output / "stage2.json").read_text())
                if role == "edge":
                    if len(messages) == 2:
                        edge_invocations[ident] += 1
                        if ident == self.ident("left") and not interrupted:
                            interrupted = True
                            raise KeyboardInterrupt()
                        return json.dumps({"tool": "trace_targets", "sites": []})
                    trace = json.loads(messages[-1]["content"])
                    report = {"bindings": [row["trace_id"] for row in trace["results"] if row["proposable"]],
                              "notes": []}
                elif role == "write":
                    self.assertIn(ident, persisted["run"]["discovery"])
                    writes.add(ident)
                    doc = data["source"][ident]
                    report = {"functions": [
                        {"function_id": ident, "purpose": "fixture", "symbols": "fixture",
                         "cases": [{"name": "default", "with": "int x", "require": "true", "ensure": "fixture"}],
                         "evidence": [{key: doc[key] for key in ("path", "start", "end")}],
                         "assumptions": [], "uncovered": [], "common_needs": [],
                         "call_requirements": [{"call_id": key, "condition": "fixture path",
                                                "available": "fixture", "needed": "fixture"}
                                               for key in task["outgoing"]]},
                    ], "edge_proposals": []}
                else:
                    self.assertNotIn("initial_trace", data)
                    self.assertEqual(data["edge_proposals"], {})
                    report = {"functions": [{"function_id": member, "status": "approved",
                                             "reason": "fixture review", "open_obligations": []}
                                            for member in data["drafts"]],
                              "call_checks": [{"call_id": key, "status": "compatible", "reason": "fixture review"}
                                              for key in data["audit_calls"]],
                              "edge_reviews": []}
                return json.dumps({"tool": "finish", "report": report})
            return model

        def execute(**kwargs):
            return run(stage1_result=self.path, output=output, model_factory=factory, max_revisions=0,
                       contract_store_root=self.root / "contracts", **kwargs)

        with self.assertRaises(KeyboardInterrupt):
            execute()
        left = self.ident("left")
        checkpoint = json.loads((output / "stage2.json").read_text())
        self.assertNotIn(left, checkpoint["run"]["discovery"])
        pending, = checkpoint["run"]["pending"].values()
        self.assertEqual((pending["kind"], pending["function_id"]), ("discover", left))

        result = execute(resume=True)
        discoveries = result["run"]["discovery"]
        target_functions = {ident for ident, node in self.nodes.items() if node["library"] == "target"}
        self.assertEqual(set(discoveries), target_functions)
        self.assertEqual(writes, set(discoveries))
        self.assertEqual(edge_invocations, Counter({ident: 2 if ident == left else 1 for ident in target_functions}))
        self.assertEqual(discoveries[self.ident("leaf")]["accepted_edges"], [])
        self.assertEqual(len(discoveries[left]["accepted_edges"]), 2)
        self.assertTrue(any(gap["kind"] == "runtime_source" for gap in discoveries[self.ident("unknown")]["gaps"]))
        self.assertIn({self.ident("recursive"), left},
                      [set(component["functions"]) for component in result["scope"]["components"]])
        self.assertEqual({self.nodes[row["caller"]]["name"] for row in result["run"]["overlay"].values()
                          if row["callee"] == self.ident("leaf")}, {"left", "right"})
        reference = self.ident("library_cb")
        self.assertNotIn(reference, result["functions"])
        self.assertEqual({row["callee"] for row in result["scope"]["reuse_boundaries"]}, {reference})
        self.assertEqual(result["status"], "partial")

        result["run"]["rules_version"] = 1
        legacy = json.dumps(result)
        checkpoint_path = output / "stage2.json"
        checkpoint_path.write_text(legacy, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "rules are incompatible"):
            execute(resume=True)
        self.assertEqual(checkpoint_path.read_text(encoding="utf-8"), legacy)
