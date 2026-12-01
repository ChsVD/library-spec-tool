import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from stage1.graph import function_id
from stage1.inputs import sha256
from stage2_next.discovery import Discovery, discover
from stage2_next.inputs import Materials
from stage2_next.preprocessing import CLANG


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

    def test_index_resolves_direct_declaration_without_a_model(self):
        entry, release = self.function("entry", 2), self.function("release", 1)
        units = self.indexed_calls(entry, release)
        text = "void release(void) {}\nvoid entry(void) { release(); }\n"
        materials = self.material(text, indexed=units)
        with patch("stage2_next.discovery.source_syntax", return_value=([[2, 20, "release"]], [])):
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
        with patch("stage2_next.discovery.source_syntax", return_value=([[2, 20, "(flag ? release : pointer)"]], [])):
            session = Discovery(self.task(), self.nodes, materials)
        result = session.validate({"site_results": [{"site_id": "clang-site", "status": "complete",
                                    "reason": "one branch established", "evidence": ["body"]}]}, [session.body])
        self.assertEqual([p["binding_kind"] for p in result["proposals"]], ["indirect_bound"])
        self.assertEqual(result["sites"]["clang-site"]["status"], "partial")
        self.assertEqual(result["gaps"][0]["site_id"], "clang-site")

    def test_source_only_confirms_direct_recursion_from_its_definition(self):
        self.function("entry", 1)
        materials = self.material("void entry(void) { entry(); }\n")
        with patch("stage2_next.discovery.source_syntax", return_value=([[1, 20, "entry"]], [])):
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
        with patch("stage2_next.discovery.source_syntax", return_value=([[4, 20, "release"]], [])):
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
            with self.subTest(mode=mode), patch("stage2_next.discovery.source_syntax", return_value=(syntax, [])):
                materials = self.material(source, compiler_flags=[f"-DMODE={mode}"])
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
        with patch("stage2_next.discovery.source_syntax", return_value=(syntax, [])):
            session = Discovery(self.task(outgoing), self.nodes, materials)
        self.assertEqual([row["status"] for row in session.sites.values()], ["unresolved"] * 3)

    def test_source_only_requires_binding_evidence_beyond_a_target_definition(self):
        self.function("entry", 2)
        self.function("release", 1)
        materials = self.material("void release(void) {}\nvoid entry(void) { release(); }\n")
        with patch("stage2_next.discovery.source_syntax", return_value=([[2, 20, "release"]], [])):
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
