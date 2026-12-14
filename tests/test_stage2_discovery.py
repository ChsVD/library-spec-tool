import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from stage1.ast_records import collect
from stage1.graph import build_graph, compute_scope, function_id
from stage1.inputs import sha256
from stage2.discovery import Discovery, discover
from stage2.graph import WorkGraph
from stage2.inputs import Materials, digest

CLANG = shutil.which("clang") or "clang"


class DiscoveryTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.path = self.root / "project/target/example.c"
        self.path.parent.mkdir(parents=True)
        self.alias = "project/target/example.c"
        self.identifiers, self.nodes = {}, {}
        self.stage1 = {"configuration": "test config", "libraries": {"target": {"snapshot_root": "project/target"}},
                       "provenance": {}, "graph": {"nodes": self.nodes}}

    def material(self, text, *, indexed=None, compiler_flags=None):
        self.path.write_text(text, encoding="utf-8")
        provenance = self.stage1["provenance"]
        provenance["snapshot_files"] = [{"path": "target/example.c", "sha256": sha256(self.path)}]
        if compiler_flags is not None:
            command = self.root / "project/compile_commands.json"
            command.write_text(json.dumps([{
                "directory": str(self.path.parent), "file": str(self.path),
                "arguments": [CLANG, *compiler_flags, "-MMD", "-MF", "example.d", "-c",
                              "-o", "example.o", str(self.path)],
            }]), encoding="utf-8")
            provenance["snapshot_files"].append({"path": "compile_commands.json", "sha256": sha256(command)})
        if indexed:
            filename = self.root / "value-flow.jsonl"
            header = {"schema_version": 1, "project": str(self.root / "project")}
            filename.write_text("\n".join(json.dumps(row) for row in [header, indexed]) + "\n", encoding="utf-8")
            provenance.update(value_flow_index=filename.name, value_flow_index_sha256=sha256(filename))
        return Materials(self.root / "stage1.json", self.stage1, self.root / "stage2", [], [], None)

    def function(self, name, line):
        source = {"path": "example.c", "line": line, "column": 6, "end_line": line}
        decl = {"name": name, "symbol": name, "type": "void (void)", "linkage": "external",
                "location": {**source, "path": str(self.path)}, "end_line": line,
                "definition": True, "previous": None}
        ident = function_id("target", source, name, decl["type"])
        self.identifiers[name] = ident
        self.nodes[ident] = {"id": ident, "name": name, "symbol": name, "type": decl["type"],
                             "status": "definition", "linkage": "external", "library": "target",
                             "source": source}
        return decl

    def task(self, outgoing=None):
        return {"kind": "discover", "function_id": self.identifiers["entry"],
                "outgoing": outgoing or {}, "task_id": "task-1"}

    def indexed_calls(self, entry, release, *, partial=False):
        loc = {"path": str(self.path), "line": 2, "column": 20}
        value = ({"choices": [{"value": {"function": "release"}, "condition": {}},
                              {"value": {"slot": "pointer"}, "condition": {}}]}
                 if partial else {"function": "release"})
        return {"source": str(self.path), "declarations": {"entry": entry, "release": release},
                "value_flow": {}, "calls": [{"caller": "entry", "callee": None if partial else "release",
                                             "location": loc, "site_id": "clang-site", "value": value}]}

    def pointer_example(self, *, gap_only=False):
        for name, line in (("first", 1), ("second", 2), ("unrelated", 3), ("entry", 4)):
            self.function(name, line)
        body = "void entry(int flag) { void (*redux)(void) = flag ? first : second; redux(); }"
        materials = self.material("void first(void) {}\nvoid second(void) {}\nvoid unrelated(void) {}\n" + body + "\n")
        loc = {"path": self.alias, "line": 4, "column": body.index("redux();") + 1}
        outgoing = {name: {"caller": self.identifiers["entry"], "callee": self.identifiers[name],
                           "kind": "internal", "location": loc,
                           "detail": {"source_kind": "indirect_candidate", "site_id": "pointer-site",
                                      "condition": condition, "evidence": "stage1_value_flow"}}
                    for name, condition in (("first", "flag"), ("second", "!flag"))}
        if gap_only:
            outgoing = {"gap": {"caller": self.identifiers["entry"], "callee": None, "kind": "unresolved",
                                "location": loc, "detail": {"site_id": "pointer-site",
                                "candidate_ids": [self.identifiers["first"], self.identifiers["second"]]}}}
        return materials, outgoing, [[4, loc["column"], "redux"]]

    def test_pointer_packet_preserves_candidates_without_confirming_them(self):
        materials, outgoing, syntax = self.pointer_example()

        def model(messages, *, timeout):
            packet = json.loads(messages[1]["content"])
            candidates = packet["definition_candidates"]
            self.assertEqual(set(candidates), {self.identifiers["first"], self.identifiers["second"]})
            for name, line in (("first", 1), ("second", 2)):
                target = candidates[self.identifiers[name]]
                self.assertEqual(target["name"], name)
                self.assertEqual(target["type"], "void (void)")
                self.assertEqual(target["linkage"], "external")
                self.assertEqual(target["source"]["path"], self.alias)
                self.assertEqual(target["source"]["line"], line)
                self.assertTrue(any(ref["start"] == line and ref["end"] == line
                                    for ref in packet["source_hints"]))
            self.assertEqual([row["detail"] for row in packet["known_calls"]],
                             [row["detail"] for row in outgoing.values()])
            self.assertEqual(packet["open_sites"]["pointer-site"]["status"], "unresolved")
            return json.dumps({"tool": "finish", "report": {"source_candidates": [], "site_results": [],
                "function_coverage": {"status": "complete", "reason": "body enumerated", "evidence": ["body"]}}})

        with patch("stage2.discovery.source_syntax", return_value=(syntax, [])):
            result = discover(self.task(outgoing), self.nodes, materials, lambda *_: model, "", 5)
        self.assertNotIn("runtime_error", result)
        self.assertEqual(result["proposals"], [])
        self.assertEqual([gap["site_id"] for gap in result["gaps"]], ["pointer-site"])

    def test_pointer_targets_can_be_bound_using_supplied_ids_and_declarations(self):
        for gap_only in (False, True):
            with self.subTest(gap_only=gap_only):
                materials, outgoing, syntax = self.pointer_example(gap_only=gap_only)

                def model(messages, *, timeout):
                    packet = json.loads(messages[1]["content"])
                    proposals = []
                    for ident, target in packet["definition_candidates"].items():
                        loc = target["source"]
                        proposals.append({"site_id": "pointer-site", "callee": ident,
                            "binding_kind": "indirect_bound", "condition": "flag" if target["name"] == "first" else "!flag",
                            "reason": "the conditional initializer supplies this function value",
                            "evidence": ["body", {"path": loc["path"], "start": loc["line"], "end": loc["line"]}],
                            "binding_evidence": ["body"]})
                    return json.dumps({"tool": "finish", "report": {"source_candidates": proposals,
                        "site_results": [{"site_id": "pointer-site", "status": "complete",
                                          "reason": "both branches of the initializer covered", "evidence": ["body"]}],
                        "function_coverage": {"status": "complete", "reason": "body enumerated", "evidence": ["body"]}}})

                with patch("stage2.discovery.source_syntax", return_value=(syntax, [])):
                    result = discover(self.task(outgoing), self.nodes, materials, lambda *_: model, "", 5)
                self.assertNotIn("runtime_error", result)
                self.assertEqual({p["callee"] for p in result["proposals"]},
                                 {self.identifiers["first"], self.identifiers["second"]})
                self.assertTrue(all(p["binding_kind"] == "indirect_bound" for p in result["proposals"]))
                self.assertEqual(result["sites"]["pointer-site"]["status"], "complete")
                self.assertEqual(result["gaps"], [])

    def test_index_resolves_direct_declaration_without_a_model(self):
        entry, release = self.function("entry", 2), self.function("release", 1)
        units = self.indexed_calls(entry, release)
        text = "void release(void) {}\nvoid entry(void) { release(); }\n"
        materials = self.material(text, indexed=units)
        with patch("stage2.discovery.source_syntax", return_value=([[2, 20, "release"]], [])):
            result = discover(self.task(), self.nodes, materials, None, "", 1, 12000)
        edge, = result["proposals"]
        self.assertEqual(edge["callee"], self.identifiers["release"])
        self.assertEqual(edge["binding_kind"], "direct")
        self.assertEqual(result["gaps"], [])

    def test_index_keeps_unresolved_target_when_an_alternative_is_known(self):
        entry, release = self.function("entry", 2), self.function("release", 1)
        units = self.indexed_calls(entry, release, partial=True)
        text = "void release(void) {}\nvoid entry(void) { (flag ? release : pointer)(); }\n"
        materials = self.material(text, indexed=units)
        with patch("stage2.discovery.source_syntax", return_value=([[2, 20, "(flag ? release : pointer)"]], [])):
            session = Discovery(self.task(), self.nodes, materials)
        _, candidates, _ = session.initial()
        self.assertEqual(candidates[self.identifiers["release"]]["name"], "release")
        result = session.validate({"site_results": [{"site_id": "clang-site", "status": "complete",
                                    "reason": "one branch established", "evidence": ["body"]}]}, [session.body])
        self.assertEqual([p["binding_kind"] for p in result["proposals"]], ["indirect_bound"])
        self.assertEqual(result["sites"]["clang-site"]["status"], "partial")
        self.assertEqual(result["gaps"][0]["site_id"], "clang-site")

    def graph_fixture(self, units, files, flags=None):
        project = self.root / "project"
        snapshot = self.root / "value-flow.jsonl"
        index = [{"schema_version": 1, "project": str(project)}, *units]
        snapshot.write_text("".join(json.dumps(row) + "\n" for row in index))
        commands = []
        for source, args in (flags or {}).items():
            commands.append({"file": str(source), "directory": str(source.parent),
                             "arguments": [CLANG, *args, "-c", str(source)]})
        if commands:
            database = project / "compile_commands.json"
            database.write_text(json.dumps(commands))
            files = [*files, database]
        graph = build_graph({"units": units, "functions": [], "edges": [], "indirect_sites": []},
                            project, {"target": self.path.parent}, set())
        entry, = (ident for ident, node in graph["nodes"].items() if node["name"] == "entry")
        self.stage1.update(graph=graph, scope=compute_scope(graph, [entry]))
        self.stage1["provenance"].update(
            value_flow_index=snapshot.name, value_flow_index_sha256=sha256(snapshot),
            snapshot_files=[{"path": file.relative_to(project).as_posix(), "sha256": sha256(file)} for file in files])
        materials = Materials(self.root / "stage1.json", self.stage1, self.root / "stage2", [], [], None)
        baseline = WorkGraph(self.stage1, materials, {})
        return materials, graph["nodes"], {"kind": "discover", "function_id": entry, "task_id": "task-1",
                                            "outgoing": baseline.outgoing[entry]}

    def two_units(self, *, all_direct=False, same_source=False):
        entry = self.function("entry", 3)
        release = self.function("release", 1)
        peer = self.function("peer", 2)
        source = "void release(void) {}\nvoid peer(void) {}\nvoid entry(void) { release(); }\n"
        self.path.write_text(source)
        first = self.indexed_calls(entry, release)
        call = first["calls"][0]
        call["location"]["line"] = 3
        second_source = self.path if same_source else self.path.with_name("other.c")
        if not same_source:
            second_source.write_text("/* fixture translation unit */\n")
        second = {"source": str(second_source), "declarations": {"entry": entry, "peer": peer}, "value_flow": {},
                  "calls": [{**call, "callee": "peer" if all_direct else None, "value": None}]}
        return [first, second], list(dict.fromkeys([self.path, second_source]))

    def test_direct_binding_preserves_unresolved_context_regardless_of_unit_order(self):
        units, files = self.two_units()
        for ordered in (units, units[::-1]):
            with self.subTest(first=ordered[0]["source"]):
                materials, nodes, task = self.graph_fixture(
                    ordered, files, {files[0]: ["-DMODE=1"], files[1]: ["-DMODE=2"]})
                with patch("stage2.discovery.source_syntax", return_value=([[3, 20, "release"]], [])):
                    session = Discovery(task, nodes, materials)
                row = session.sites["clang-site"]
                self.assertEqual(row["status"], "partial")
                self.assertEqual({(ctx["translation_unit"], ctx["status"]) for ctx in row["contexts"].values()},
                                 {("project/target/example.c", "complete"), ("project/target/other.c", "unresolved")})
                for ctx in row["contexts"].values():
                    command = materials.compile_records[ctx["translation_unit"]]
                    self.assertEqual(ctx["compile_command_sha256"], digest(command))
                graph = WorkGraph(self.stage1, materials, {task["function_id"]: session.result()})
                self.assertEqual(sorted(call["kind"] for call in graph.calls.values()), ["internal", "unresolved"])
                self.assertTrue(any(gap.get("reason") == "unresolved_indirect_call" for gap in graph.coverage_gaps))

                # Site-level legacy status cannot consume a baseline gap even
                # when its source position and site ID are exact.
                legacy = {"sites": {"clang-site": {"status": "complete", "location": row["location"]}}}
                graph = WorkGraph(self.stage1, materials, {task["function_id"]: legacy})
                self.assertEqual([gap["reason"] for gap in graph.coverage_gaps], ["unresolved_indirect_call"])

    def test_contextual_source_proof_closes_indexed_gap(self):
        units, files = self.two_units()
        materials, nodes, task = self.graph_fixture(units, files)
        with patch("stage2.discovery.source_syntax", return_value=([[3, 20, "release"]], [])):
            session = Discovery(task, nodes, materials)
        row = session.sites["clang-site"]
        pending, = (ident for ident, ctx in row["contexts"].items() if ctx["status"] == "unresolved")
        known, = (ident for ident, ctx in row["contexts"].items() if ctx["status"] == "complete")
        evidence = materials.read(self.alias, 2, 2)
        candidate = {"site_id": "clang-site", "callee": self.identifiers["peer"], "binding_kind": "indirect_bound",
                     "condition": "second translation unit", "reason": "fixture supplies this value",
                     "evidence": ["body", {k: evidence[k] for k in ("path", "start", "end")}],
                     "binding_evidence": ["body"]}
        done = {"site_id": "clang-site", "status": "complete", "reason": "all targets established",
                "evidence": ["body"]}
        for context_id, expected in ((known, "partial"), (pending, "complete")):
            with self.subTest(context_id=context_id):
                result = session.validate({"source_candidates": [{**candidate, "context_id": context_id}],
                    "site_results": [{**done, "context_id": context_id}]}, [session.body, evidence])
                self.assertEqual(result["sites"]["clang-site"]["status"], expected)
                graph = WorkGraph(self.stage1, materials, {task["function_id"]: result})
                self.assertEqual(any(call["kind"] == "unresolved" for call in graph.calls.values()),
                                 expected == "partial")
                self.assertEqual({call["callee"] for call in graph.calls.values() if call["kind"] == "internal"},
                                 {self.identifiers["release"], self.identifiers["peer"]})

    def test_contexts_all_direct_complete_with_union_of_targets(self):
        units, files = self.two_units(all_direct=True)
        materials, nodes, task = self.graph_fixture(units, files)
        with patch("stage2.discovery.source_syntax", return_value=([[3, 20, "release"]], [])):
            result = discover(task, nodes, materials, None, "", 5)
        row = result["sites"]["clang-site"]
        self.assertEqual(row["status"], "complete")
        self.assertEqual({target for ctx in row["contexts"].values() for target in ctx["targets"]},
                         {self.identifiers["release"], self.identifiers["peer"]})
        self.assertEqual(result["gaps"], [])

    def test_duplicate_translation_unit_identity_keeps_gap_open(self):
        units, files = self.two_units(same_source=True)
        materials, nodes, task = self.graph_fixture(units, files)
        with patch("stage2.discovery.source_syntax", return_value=([[3, 20, "release"]], [])):
            session = Discovery(task, nodes, materials)
        row = session.sites["clang-site"]
        context, = row["contexts"].values()
        self.assertTrue(context["ambiguous"])
        self.assertEqual(row["status"], "partial")
        result = session.result()
        graph = WorkGraph(self.stage1, materials, {task["function_id"]: result})
        self.assertTrue(any(call["kind"] == "unresolved" for call in graph.calls.values()))

    @unittest.skipUnless(Path(CLANG).is_file(), "requires Clang")
    def test_clang_header_call_is_direct_in_one_unit_and_indirect_in_another(self):
        project = self.root / "project"
        header = self.path.with_name("entry.h")
        header.write_text("static void entry(void) { helper(); }\n")
        first, second = self.path.with_name("a.c"), self.path.with_name("b.c")
        first.write_text('static void helper(void) {}\n#include "entry.h"\n')
        second.write_text('static void (*helper)(void);\n#include "entry.h"\n')
        units = []
        for unit in (first, second):
            ast = subprocess.check_output([CLANG, "-Xclang", "-ast-dump=json", "-fsyntax-only", str(unit)], text=True)
            units.append(collect(json.loads(ast), unit, unit.parent, project))
        self.assertEqual(units[0]["calls"][0]["site_id"], units[1]["calls"][0]["site_id"])
        self.assertIsNotNone(units[0]["calls"][0]["callee"])
        self.assertIsNone(units[1]["calls"][0]["callee"])
        materials, nodes, task = self.graph_fixture(units, [header, first, second])
        with patch("stage2.discovery.source_syntax", return_value=([[1, 27, "helper"]], [])):
            session = Discovery(task, nodes, materials)
        row, = session.sites.values()
        self.assertEqual(row["status"], "partial")
        graph = WorkGraph(self.stage1, materials, {task["function_id"]: session.result()})
        self.assertEqual(sorted(call["kind"] for call in graph.calls.values()), ["internal", "unresolved"])

    def test_source_only_confirms_direct_recursion_from_its_definition(self):
        self.function("entry", 1)
        materials = self.material("void entry(void) { entry(); }\n")
        with patch("stage2.discovery.source_syntax", return_value=([[1, 20, "entry"]], [])):
            session = Discovery(self.task(), self.nodes, materials)
        source_id, = session.sites
        report = {"source_candidates": [{"site_id": source_id, "callee": self.identifiers["entry"],
                                         "binding_kind": "direct", "condition": "on entry",
                                         "reason": "definition declares itself in this function body",
                                         "evidence": ["body"], "binding_evidence": ["body"]}],
                  "site_results": [{"site_id": source_id, "status": "complete",
                                    "reason": "direct recursion", "evidence": ["body"]}],
                  "function_coverage": {"status": "complete", "reason": "full body", "evidence": ["body"]}}
        result = session.validate(report, [session.body])
        edge, = result["proposals"]
        self.assertEqual(edge["caller"], edge["callee"])
        self.assertEqual(result["gaps"], [])
        self.assertEqual(result["material_warnings"][0]["reason"], "missing_translation_unit_index")
        with self.assertRaisesRegex(ValueError, "not delivered"):
            session.validate(report, [])

    def test_source_exchange_accepts_separate_delivered_binding_evidence(self):
        self.function("entry", 4)
        self.function("release", 3)
        materials = self.material(
            "void release(void);\n/* forward declaration */\n"
            "void release(void) {}\nvoid entry(void) { release(); }\n"
        )
        forward = {"path": self.alias, "start": 1, "end": 2}
        declared_at = {"path": self.alias, "start": 1, "end": 1}
        target = {"path": self.alias, "start": 3, "end": 3}
        with patch("stage2.discovery.source_syntax", return_value=([[4, 20, "release"]], [])):
            session = Discovery(self.task(), self.nodes, materials)
            site, = session.sites
            for already_cited in ([], [declared_at]):
                with self.subTest(already_cited=already_cited):
                    # The OpenSSL gate returned both disjoint references and shorter overlapping references.
                    report = {
                        "source_candidates": [{
                            "site_id": site, "callee": self.identifiers["release"], "binding_kind": "direct",
                            "condition": "when reached", "reason": "the visible forward declaration identifies this definition",
                            "evidence": ["L4", target, *already_cited], "binding_evidence": [forward],
                        }],
                        "site_results": [{"site_id": site, "status": "complete",
                                          "reason": "the declaration fixes the target", "evidence": ["L4"]}],
                        "function_coverage": {"status": "complete", "reason": "one call", "evidence": ["body"]},
                    }
                    with self.assertRaisesRegex(ValueError, "not delivered"):
                        session.validate(report, [session.body, materials.read(**target)])
                    actions = iter([
                        {"tool": "read", **forward},
                        {"tool": "finish", "report": report},
                    ])
                    result = discover(self.task(), self.nodes, materials,
                                      lambda *_: lambda messages, timeout: json.dumps(next(actions)),
                                      "", 5, 12000)
                    edge, = result["proposals"]
                    self.assertEqual(edge["binding_evidence"], [forward])
                    self.assertEqual(edge["evidence"], [
                        {"path": self.alias, "start": 4, "end": 4}, target, *already_cited, forward
                    ])
                    self.assertEqual(result["gaps"], [])
                    self.assertEqual(result["telemetry"][0]["rounds"], 2)

    @unittest.skipUnless(Path(CLANG).is_file(), "requires Clang")
    def test_empty_macro_is_closed_only_in_the_recorded_configuration(self):
        self.function("entry", 6)
        source = (
            "#if MODE\n#define LEAVE(x) callback()\n#else\n#define LEAVE(x)\n#endif\n"
            "void entry(void (*callback)(void)) {\n    LEAVE(0);\n    callback();\n}\n"
        )
        node = self.nodes[self.identifiers["entry"]]
        node["source"]["end_line"] = 9
        node["translation_units"] = [{"library": "target", "path": "example.c"}]
        self.stage1["provenance"].update(
            clang_version=subprocess.check_output([CLANG, "--version"], text=True).splitlines()[0],
            clang_default_target=subprocess.check_output([CLANG, "-dumpmachine"], text=True).strip(),
        )
        syntax = [[7, 5, "LEAVE"], [8, 5, "callback"]]
        for mode in (0, 1):
            with self.subTest(mode=mode), patch("stage2.discovery.source_syntax", return_value=(syntax, [])):
                materials = self.material(source, compiler_flags=["-g", f"-DMODE={mode}"])
                session = Discovery(self.task(), self.nodes, materials)
                sites = {row["location"]["line"]: (key, row) for key, row in session.sites.items()}
                macro_id, macro = sites[7]
                callback_id, callback = sites[8]
                self.assertEqual(callback["status"], "unresolved")
                self.assertEqual(macro["status"], "no_call" if mode == 0 else "unresolved")
                report = {
                    "site_results": [{"site_id": macro_id, "status": "no_call", "reason": "empty", "evidence": ["L7"]}],
                    "function_coverage": {"status": "complete", "reason": "both positions enumerated", "evidence": ["body"]},
                }
                if mode == 0:
                    result = session.validate(report, [session.body])
                    self.assertEqual(result["proposals"], [])
                    self.assertEqual([g["site_id"] for g in result["gaps"]], [callback_id])
                    self.assertEqual(macro["preprocessing"]["definition"]["start"], 4)
                    self.assertEqual(macro["preprocessing"]["expansion"], ";")
                else:
                    with self.assertRaisesRegex(ValueError, "preprocessing proof"):
                        session.validate(report, [session.body])
                report["site_results"][0]["site_id"] = callback_id
                with self.assertRaisesRegex(ValueError, "preprocessing proof"):
                    session.validate(report, [session.body])

    @unittest.skipUnless(Path(CLANG).is_file(), "requires Clang")
    def test_pinned_compiler_inherits_environment_even_when_path_changes(self):
        self.function("entry", 3)
        node = self.nodes[self.identifiers["entry"]]
        node["source"]["end_line"] = 5
        node["translation_units"] = [{"library": "target", "path": "example.c"}]
        headers = self.root / "headers"
        headers.mkdir()
        (headers / "environment.h").write_text("/* found through CPATH */\n")
        executable = self.root / "tool chain" / "clang"
        executable.parent.mkdir()
        marker = self.root / "invocations"
        inherited = {"LD_LIBRARY_PATH": str(self.root / "lib"), "CPATH": str(headers),
                     "C_INCLUDE_PATH": str(headers), "LST_TEST_TOOLCHAIN": "inherited"}
        executable.write_text(
            f"#!{sys.executable}\nimport os\n"
            f"assert all(os.environ.get(k) == v for k, v in {inherited!r}.items())\n"
            f"with open({str(marker)!r}, 'a') as stream: stream.write('called\\n')\n"
            f"os.execv({CLANG!r}, [{CLANG!r}, * __import__('sys').argv[1:]])\n"
        )
        executable.chmod(0o755)
        self.stage1["provenance"].update(
            clang_path=str(executable),
            clang_version=subprocess.check_output([CLANG, "--version"], text=True).splitlines()[0],
            clang_default_target=subprocess.check_output([CLANG, "-dumpmachine"], text=True).strip(),
        )
        materials = self.material('#include <environment.h>\n#define LEAVE()\nvoid entry(void) {\n    LEAVE();\n}\n',
                                  compiler_flags=[])
        with patch.dict(os.environ, {**inherited, "PATH": str(self.root / "empty-path")}), \
                patch("stage2.discovery.source_syntax", return_value=([[4, 5, "LEAVE"]], [])):
            session = Discovery(self.task(), self.nodes, materials)
        self.assertEqual(next(iter(session.sites.values()))["status"], "no_call")
        self.assertEqual(marker.read_text().splitlines(), ["called"] * 3)
        # A missing recorded executable must not silently pick another clang from PATH.
        executable.unlink()
        with patch("stage2.discovery.source_syntax", return_value=([[4, 5, "LEAVE"]], [])):
            with self.assertRaisesRegex(ValueError, "Clang executable"):
                Discovery(self.task(), self.nodes, materials)

    @unittest.skipUnless(Path(CLANG).is_file(), "requires Clang")
    def test_empty_macro_proof_avoids_multiple_expressions_and_prior_bindings(self):
        self.function("entry", 2)
        node = self.nodes[self.identifiers["entry"]]
        node["source"]["end_line"] = 5
        node["translation_units"] = [{"library": "target", "path": "example.c"}]
        self.stage1["provenance"].update(
            clang_version=subprocess.check_output([CLANG, "--version"], text=True).splitlines()[0],
            clang_default_target=subprocess.check_output([CLANG, "-dumpmachine"], text=True).strip(),
        )
        syntax = [[3, 5, "LEAVE"], [3, 14, "other"], [4, 5, "LEAVE"]]
        text = "#define LEAVE()\nvoid entry(void) {\n    LEAVE(); other();\n    LEAVE();\n}\n"
        materials = self.material(text, compiler_flags=[])
        outgoing = {"call": {"caller": node["id"], "callee": None, "kind": "unresolved",
                             "location": {"path": self.alias, "line": 4, "column": 5}}}
        with patch("stage2.discovery.source_syntax", return_value=(syntax, [])):
            session = Discovery(self.task(outgoing), self.nodes, materials)
        self.assertEqual([row["status"] for row in session.sites.values()], ["unresolved"] * 3)

    def test_source_only_requires_binding_evidence_beyond_a_target_definition(self):
        self.function("entry", 2)
        self.function("release", 1)
        materials = self.material("void release(void) {}\nvoid entry(void) { release(); }\n")
        with patch("stage2.discovery.source_syntax", return_value=([[2, 20, "release"]], [])):
            session = Discovery(self.task(), self.nodes, materials)
        key, = session.sites
        target = {"path": self.alias, "start": 1, "end": 1}
        report = {"source_candidates": [{"site_id": key, "callee": self.identifiers["release"],
                                         "binding_kind": "direct", "condition": "always", "reason": "same symbol",
                                         "evidence": [target, "body"], "binding_evidence": [target]}]}
        with self.assertRaisesRegex(ValueError, "outside the target definition"):
            session.validate(report, [session.body, materials.read(**target)])


if __name__ == "__main__":
    unittest.main()
