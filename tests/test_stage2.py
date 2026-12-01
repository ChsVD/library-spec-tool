"""Stage-two pipeline tests with fixed writer and reviewer responses."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from stage1.graph import compute_scope
from stage1.inputs import sha256
from stage1.pipeline import analyze
from stage2.exchange import validate_review
from stage2.pipeline import run


class StageTwoTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        project = self.root / "stage1/project"
        self.project = project
        self.nodes = {}
        self.edges = {}
        self.gaps = []
        self.output = self.root / "stage2"
        self.writes = []
        self.audits = []
        self.review_tasks = []
        self.edge_tasks = []
        self.interrupt = None
        self.conflict = set()
        self.body_obligations = {}

    def test_cli_freezes_effective_model_settings_from_configuration(self):
        from stage2 import __main__ as cli
        config_dir = self.root / ".codex"
        config_dir.mkdir()
        (config_dir / "config.toml").write_text('model = "configured"\nmodel_reasoning_effort = "high"\n')
        with patch.object(cli.Path, "home", return_value=self.root), patch.object(cli, "run") as entry, \
                patch.object(cli, "CodexModel") as backend, patch("builtins.print"):
            entry.return_value = {"status": "completed", "functions": {}, "contract_changes": ""}
            cli.main(["--stage1", "graph", "--output", "run", "--model", "explicit"])
            options = entry.call_args.kwargs
            self.assertEqual(options["model_identity"],
                             {"backend": "codex", "model": "explicit", "reasoning_effort": "high"})
            options["model_factory"]("review", "f")
            backend.assert_called_once_with("explicit", reasoning_effort="high")

    def source(self, name, text, library="target", definition=True):
        path = self.project / library / (name + ".c")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text + "\n")
        self.nodes[name] = {
            "id": name, "name": name, "symbol": name, "library": library, "type": "int (void)",
            "source": {"path": path.name, "line": 1, "column": 1, "end_line": len(text.splitlines())},
            "status": "definition" if definition else "reference_declaration",
        }

    def edge(self, caller, callee):
        self.edges[f"{caller}-{callee}"] = {
            "caller": caller, "callee": callee,
            "callsites": [{"path": self.nodes[caller]["source"]["path"], "line": 1, "column": 1,
                           "kind": "direct", "evidence": "fixture"}],
        }

    def prepare(self, entries=()):
        graph = {"nodes": self.nodes, "edges": self.edges, "analysis_gaps": self.gaps, "external_calls": []}
        scope = compute_scope(graph, entries)
        self.input = self.root / "stage1/stage1.json"
        raw = self.input.with_name("clang.json")
        raw.write_text(json.dumps({"units": [
            {"source": str(file), "declarations": {}, "calls": [], "value_flow": {"slots": {}, "writes": []}}
            for file in self.project.rglob("*.c")
        ]}))
        libraries = {node["library"] for node in self.nodes.values()}
        self.input.write_text(json.dumps({
            "schema_version": 1, "status": "partial_analysis" if self.gaps else "analysis_completed",
            "configuration": "Linux x86_64",
            "libraries": {name: {"snapshot_root": "project/" + name} for name in libraries},
            "graph": graph, "scope": scope, "coverage": {"translation_units": []},
            "provenance": {"raw_graph": raw.name, "raw_graph_sha256": sha256(raw), "snapshot_files": [
                {"path": file.relative_to(self.project).as_posix(), "sha256": sha256(file)}
                for file in self.project.rglob("*") if file.is_file()
            ]},
        }))

    def factory(self, role, ident):
        def model(messages, timeout):
            data = json.loads(messages[1]["content"])
            task = data["task"]
            if role == "edge":
                self.edge_tasks.extend(task["members"])
                return json.dumps({"tool": "finish", "report": {"bindings": [], "notes": [], "function_coverage": {"status": "complete", "reason": "fixture body enumerated", "evidence": [{k: data["source"][ident][k] for k in ("path", "start", "end")}]}}})
            if role == "write":
                if self.interrupt in task["members"]:
                    raise KeyboardInterrupt()
                first = len(messages) == 2
                if first:
                    self.writes.append(tuple(task["members"]))
                report = {"functions": [], "edge_proposals": []}
                for function, source in data["source"].items():
                    evidence = [{key: source[key] for key in ("path", "start", "end")}]
                    report["functions"].append({
                        "function_id": function, "purpose": "fixture", "symbols": "fixture",
                        "cases": [{"name": "default", "with": "none", "require": "true", "ensure": "fixture"}],
                        "assumptions": [], "uncovered": [], "evidence": evidence,
                        "call_requirements": [
                            {"call_id": k, "condition": f"scenario for {function}",
                             "available": "fixture resources", "needed": "fixture guarantee"}
                            for k, call in task["outgoing"].items() if call["caller"] == function
                        ],
                        "common_needs": [{
                            "kind": "definition", "use": "default postcondition",
                            "need": "fixture representation", "evidence": evidence,
                        }] if function == "entry" else [],
                    })
            else:
                self.audits.append((tuple(task["members"]), data["audit_calls"]))
                self.review_tasks.append(task)
                report = {
                    "functions": [{"function_id": ident, "reason": "fixture",
                                   "status": "conditional" if ident in self.body_obligations else "approved",
                                   "open_obligations": self.body_obligations.get(ident, [])}
                                  for ident in data["drafts"]],
                    "call_checks": [
                        {"call_id": k, "status": ("conflict" if row["call"]["callee"] in self.conflict else
                                                  "unknown" if row["incomplete"]
                                                  else "compatible"), "reason": "fixture review"}
                        for k, row in data["audit_calls"].items()
                    ],
                    "edge_reviews": [],
                }
            return json.dumps({"tool": "finish", "report": report})
        return model

    def run_stage(self, *, model_factory=None, **kwargs):
        return run(stage1_result=self.input, output=self.output, model_factory=model_factory or self.factory,
                   max_revisions=0, **kwargs)

    def test_multi_caller_and_recursive_contracts(self):
        for ident in ("entry", "other", "leaf", "a", "b"):
            self.source(ident, f"int {ident}(void) {{ return 0; }}")
        for caller, callee in [("entry", "leaf"), ("other", "leaf"), ("leaf", "a"), ("a", "b"), ("b", "a")]:
            self.edge(caller, callee)
        self.prepare()
        result = self.run_stage()
        self.assertEqual(result["status"], "completed")
        inbound = [row for _, audit in self.audits for row in audit.values()
                   if row["call"]["callee"] == "leaf" and not row["incomplete"]]
        self.assertEqual({row["requirement"]["condition"] for row in inbound},
                         {"scenario for entry", "scenario for other"})
        self.assertTrue(any(set(row["functions"]) == {"a", "b"} for row in result["scope"]["components"]))
        self.assertEqual(set(self.edge_tasks), {"entry", "other", "leaf", "a", "b"})
        self.assertTrue(result["functions"]["entry"]["draft"]["common_needs"])

    def test_legal_writable_pointer_body_and_distinct_call_results(self):
        self.source("write_value", "int write_value(int *p) { *p = 5; return 0; }")
        self.source("entry", "int entry(int *p) { return write_value(p); }")
        self.edge("entry", "write_value")
        for argument, call_status, final, call_reason in (
            ("&local", "compatible", "completed", "entry.c:1 passes its writable local"),
            ("p", "unknown", "partial", "entry.c:1 has no evidence of writable storage for p"),
            ("0", "conflict", "partial", "entry.c:1 passes null, violating writable.Require"),
        ):
            with self.subTest(argument=argument):
                source = self.project / "target/entry.c"
                source.write_text(f"int entry(int *p) {{ int local; return write_value({argument}); }}\n")
                self.prepare(["entry"])
                self.output = self.root / call_status

                def factory(role, ident):
                    original = self.factory(role, ident)

                    def model(messages, timeout):
                        data = json.loads(messages[1]["content"])
                        response = json.loads(original(messages, timeout))
                        if role == "write" and ident == "write_value":
                            draft, = response["report"]["functions"]
                            draft["cases"] = [{"name": "writable", "with": "p",
                                               "require": "p points to a writable int",
                                               "ensure": "*p is 5 and the return value is 0"}]
                        if data["task"]["kind"] == "compare_call":
                            audit, = data["audit_calls"].values()
                            self.assertEqual(audit["callee_cases"][0]["name"], "writable")
                            caller = data["source"]["entry"]
                            self.assertIn(f"write_value({argument})", caller["text"])
                            check, = response["report"]["call_checks"]
                            local = {"compatible": "unconditional", "unknown": "insufficient",
                                     "conflict": "conflict"}[call_status]
                            check.update(status=call_status, reason=call_reason, local_match={
                                "status": local, "gaps": [call_reason] if local == "insufficient" else [],
                                "cases": [{"case": "writable", "entry": call_reason,
                                           "exit": "return zero follows when the write is legal",
                                           "obligations": [],
                                           "evidence": [{"path": caller["path"], "start": 1, "end": 1}]}],
                            })
                        return json.dumps(response)
                    return model

                result = self.run_stage(model_factory=factory)
                record = result["functions"]["write_value"]
                self.assertEqual(result["status"], final)
                self.assertEqual(record["status"], "approved")
                self.assertEqual(result["functions"]["entry"]["status"], "approved")
                self.assertEqual(record["body_review"], {"status": "approved", "reason": "fixture",
                                                        "open_obligations": []})
                check, = result["call_checks"].values()
                self.assertEqual((check["status"], check["reason"]), (call_status, call_reason))
                self.assertEqual(check["local_match"]["status"],
                                 {"compatible": "unconditional", "unknown": "insufficient",
                                  "conflict": "conflict"}[call_status])

    def test_local_match_tracks_prior_provider_and_refreshes_only_consumers(self):
        self.source("entry", "int entry(void) {\n int resource = allocate();\n"
                    " maybe_invalidate(resource);\n initialize(resource);\n return later();\n}")
        for name in ("allocate", "maybe_invalidate", "initialize", "later"):
            self.source(name, f"int {name}(void) {{ return 0; }}")
        for line, callee in enumerate(("allocate", "maybe_invalidate", "initialize", "later"), 2):
            self.edge("entry", callee)
            self.edges[f"entry-{callee}"]["callsites"][0]["line"] = line
        self.prepare(["entry"])
        refreshes = []

        def factory(role, ident):
            original = self.factory(role, ident)

            def model(messages, timeout):
                data = json.loads(messages[1]["content"])
                response = json.loads(original(messages, timeout))
                if role != "review":
                    return json.dumps(response)
                for check in response["report"]["call_checks"]:
                    audit = data["audit_calls"][check["call_id"]]
                    call = audit["call"]
                    if data["task"]["kind"] == "compare_call":
                        refreshes.append(call["callee"])
                    if call["callee"] != "initialize":
                        continue
                    prior, provider = next((key, data["prior_call_material"][key]) for key in audit["prior_calls"]
                                           if data["prior_call_material"][key]["call"]["callee"] == "allocate")
                    path = call["location"]["path"]
                    if audit["incomplete"] or not provider["cases"]:
                        check.update(status="unknown", local_match={"status": "insufficient", "cases": [],
                                     "gaps": ["allocator or initializer contract awaits review"], "gap_calls": [prior]})
                        continue
                    case = {"case": "default", "entry": "reachable path provides input",
                            "exit": "return supports caller need",
                            "obligations": [{"call_id": prior, "case": "default", "guarantee": "fixture"}],
                            "evidence": [{"path": path, "start": 2, "end": 4}]}
                    check.update(status="unknown", local_match={"status": "conditional", "cases": [case], "gaps": []})
                return json.dumps(response)
            return model

        result = self.run_stage(model_factory=factory)
        self.assertIn("initialize", refreshes)
        rows = result["functions"]
        initializer, = (key for key, call in result["calls"].items() if call["callee"] == "initialize")
        check = result["call_checks"][initializer]
        self.assertEqual(check["local_match"]["status"], "conditional")
        self.assertEqual(rows["initialize"]["body_review"]["status"], "approved")
        result["function_records"]["allocate"]["body_review"]["reason"] = "changed provider evidence"
        (self.output / "stage2.json").write_text(json.dumps(result))
        self.writes.clear()
        refreshes.clear()
        updated = self.run_stage(resume=True, model_factory=factory)
        self.assertEqual(self.writes, [])
        self.assertEqual(set(refreshes), {"allocate", "initialize"})
        self.assertEqual(updated["functions"]["later"], rows["later"])
        refreshed = updated["call_checks"][initializer]
        self.assertNotEqual(refreshed["local_match_binding"], check["local_match_binding"])

        updated["function_records"]["maybe_invalidate"]["body_review"]["reason"] = "changed potential invalidator"
        (self.output / "stage2.json").write_text(json.dumps(updated))
        refreshes.clear()
        invalidated = self.run_stage(resume=True, model_factory=factory)
        self.assertEqual(set(refreshes), {"maybe_invalidate", "initialize"})
        self.assertEqual(invalidated["functions"]["later"], rows["later"])
        refreshes.clear()
        self.run_stage(resume=True, model_factory=factory)
        self.assertEqual(refreshes, [])

    def test_path_local_obligation_survives_compatible_call_until_contract_review(self):
        self.source("entry", "char *entry(char *p) { return render(p, 0); }")
        self.source("render", "char *render(char *old, const char *fmt) {\n"
                    "    if (!fmt) return old;\n"
                    "    char *small = resize(old);\n"
                    "    return small ? small : old;\n}")
        self.source("resize", "char *resize(char *old);", "proven", False)
        self.edge("entry", "render")
        self.edge("render", "resize")
        self.prepare(["entry"])
        obligation = {"case": "with format", "guarantee": "old remains live on shrink failure",
                      "missing": "an applicable resize failure guarantee"}

        def factory(role, ident):
            original = self.factory(role, ident)

            def model(messages, timeout):
                data = json.loads(messages[1]["content"])
                response = json.loads(original(messages, timeout))
                if ident == "render" and role != "edge" and response["report"]["functions"]:
                    row, = response["report"]["functions"]
                    if role == "write":
                        row["cases"] = [
                            {"name": "no format", "with": "old", "require": "fmt == 0", "ensure": "returns old"},
                            {"name": "with format", "with": "old", "require": "fmt != 0",
                             "ensure": "returns a live buffer even after shrink failure"},
                        ]
                    else:
                        checks = response["report"]["call_checks"]
                        for check in checks:
                            call = data["audit_calls"][check["call_id"]]["call"]
                            if call["callee"] == "render":
                                check.update(reason="entry.c:1 passes null fmt and skips resize")
                        if "resize" not in data["reuse_contracts"]:
                            row.update(status="conditional", open_obligations=[obligation])
                        else:
                            self.assertIn("keeps old live", data["reuse_contracts"]["resize"]["text"])
                return json.dumps(response)
            return model

        first = self.run_stage(model_factory=factory)
        row = first["functions"]["render"]
        call = next(check for key, check in first["call_checks"].items()
                    if first["calls"][key]["callee"] == "render")
        self.assertEqual(call["status"], "compatible")
        self.assertEqual(row["status"], "conditional")
        self.assertEqual(row["body_review"]["open_obligations"], [obligation])

        contract = self.root / "resize.txt"
        contract.write_text("The configured resize keeps old live when it returns null.\n")
        mapping = self.root / "contracts.json"
        mapping.write_text(json.dumps({"resize": {"path": contract.name, "start": 1, "end": 1}}))
        with self.assertRaisesRegex(ValueError, "use a new run directory"):
            self.run_stage(model_factory=factory, reuse_contracts=mapping, resume=True)
        self.output = self.root / "with-contract"
        second = self.run_stage(model_factory=factory, reuse_contracts=mapping)
        reviewed = second["functions"]["render"]
        self.assertEqual(reviewed["status"], "approved")
        self.assertEqual(reviewed["body_review"]["status"], "approved")
        self.assertEqual(reviewed["body_review"]["open_obligations"], [])
        self.assertTrue(all(check["status"] == "compatible" for check in second["call_checks"].values()))

    def test_body_review_validation_checks_obligations_against_current_cases(self):
        task = {"members": ["f"]}
        drafts = {"f": {"cases": [{"name": "reachable case"}]}}
        obligation = {"case": "reachable case", "guarantee": "resource remains live", "missing": "contract"}
        for status, obligations, error in (
            ("approved", [obligation], "approved body"),
            ("conditional", [], "conditional body"),
            ("conditional", [{**obligation, "case": "obsolete case"}], "draft case"),
            ("conditional", [{**obligation, "guarantee": " "}], "guarantee must"),
            ("conditional", [{**obligation, "missing": None}], "missing must"),
            ("conditional", [{**obligation, "evidence": "extra"}], "requires exactly"),
        ):
            with self.subTest(status=status, obligations=obligations):
                row = {"function_id": "f", "status": status, "reason": "fixture",
                       "open_obligations": obligations}
                report = {"functions": [row], "call_checks": [], "edge_reviews": []}
                with self.assertRaisesRegex(ValueError, error):
                    validate_review(report, task, drafts, {}, {})

    def test_recursive_member_batches_resume_at_exact_count_and_review_both_endpoints(self):
        for ident in ("entry", "a", "b", "c", "d", "e", "tail"):
            self.source(ident, f"int {ident}(void) {{ return 0; }}")
        for caller, callee in [("entry", "a"), ("a", "b"), ("b", "c"), ("c", "d"),
                               ("d", "e"), ("e", "a"), ("e", "tail")]:
            self.edge(caller, callee)
        obligation = {"case": "default", "guarantee": "resource lifetime",
                      "missing": "allocator contract for this build"}
        self.body_obligations["c"] = [obligation]
        self.prepare(["entry"])
        first = self.run_stage(stop_after_functions=4, member_batch_size=2)
        self.assertEqual(self.writes, [("entry",), ("a",), ("b",), ("c",)])
        self.assertEqual(set(first["functions"]), {"entry", "a", "b", "c"})
        self.assertEqual(first["status"], "partial")
        self.assertTrue(any(set(row["functions"]) == {"a", "b", "c", "d", "e"}
                            for row in first["scope"]["components"]))
        calls = {(row["caller"], row["callee"]): key for key, row in first["calls"].items()}
        forward = calls["c", "d"]
        backward = calls["e", "a"]
        self.assertEqual(first["call_checks"][forward]["status"], "pending")
        self.assertEqual(first["call_checks"][backward]["status"], "pending")
        self.assertEqual(first["call_checks"][calls["b", "c"]]["status"], "compatible")

        self.writes.clear()
        later = self.run_stage(resume=True, stop_after_functions=6)
        self.assertEqual(self.writes, [("d",), ("e",)])
        self.assertEqual(len(later["functions"]), 6)
        self.assertEqual(later["functions"]["entry"], first["functions"]["entry"])
        self.assertEqual(later["functions"]["a"]["status"], "approved")
        for check in (forward, backward):
            self.assertEqual(later["call_checks"][check]["status"], "compatible")
        self.assertEqual(later["functions"]["c"]["body_review"], first["functions"]["c"]["body_review"])
        self.assertEqual(later["functions"]["c"]["body_review"]["open_obligations"], [obligation])
        self.assertEqual(later["functions"]["c"]["status"], "conditional")

        self.writes.clear()
        result = self.run_stage(resume=True)
        self.assertEqual(self.writes, [("tail",)])
        self.assertEqual(result["status"], "partial")

    def test_recursive_call_waits_for_second_endpoint_and_conflict_is_reported_on_resume(self):
        self.source("a", "int a(int depth) { return depth ? b(0, depth - 1) : 0; }")
        self.source("b", "int b(int *p, int depth) { *p = 1; return a(depth); }")
        self.edge("a", "b")
        self.edge("b", "a")
        self.prepare(["a"])
        self.conflict.add("b")
        first = self.run_stage(member_batch_size=1, stop_after_functions=1)
        a = first["functions"]["a"]
        call_id = next(key for key, call in first["calls"].items() if call["callee"] == "b")
        self.assertFalse(any(call_id in audit for _, audit in self.audits))
        self.assertEqual(a["body_review"]["status"], "approved")
        self.assertEqual(a["status"], "approved")
        self.assertEqual(first["call_checks"][call_id]["review_state"], "unreviewed")
        self.assertEqual(first["call_checks"][call_id]["status"], "pending")

        result = self.run_stage(resume=True)
        for ident in ("a", "b"):
            with self.subTest(ident=ident):
                row = result["functions"][ident]
                self.assertEqual(row["body_review"]["status"], "approved")
                self.assertEqual(row["status"], "approved")
        self.assertEqual(result["call_checks"][call_id]["status"], "conflict")

    def test_recursive_checks_are_refreshed_when_bound_peer_changes(self):
        self.source("a", "int a(int depth) { return depth ? b(depth - 1) : 0; }")
        self.source("b", "int b(int depth) { return depth ? a(depth - 1) : 0; }")
        self.edge("a", "b")
        self.edge("b", "a")
        self.prepare(["a"])
        result = self.run_stage()
        call_id = next(key for key, call in result["calls"].items() if call["callee"] == "b")
        result["function_records"]["b"]["draft"]["cases"][0]["require"] = "amended input clause"
        (self.output / "stage2.json").write_text(json.dumps(result))
        self.conflict.add("b")
        updated = self.run_stage(resume=True)
        for ident in ("a", "b"):
            self.assertEqual(updated["functions"][ident]["body_review"]["status"], "approved")
        self.assertEqual(updated["call_checks"][call_id]["status"], "conflict")

    def test_recursive_budget_failure_records_reason_without_body_review(self):
        for caller, callee in [("a", "b"), ("b", "a")]:
            self.source(caller, f"int {caller}(void) {{ return {callee}(); }}")
            self.edge(caller, callee)
        self.prepare(["a"])

        def factory(role, ident):
            if role == "review" and ident == "a":
                return lambda messages, timeout: " " * 100_001
            return self.factory(role, ident)

        result = self.run_stage(model_factory=factory, member_batch_size=1)
        pending = result["functions"]["a"]
        self.assertEqual(pending["status"], "pending")
        self.assertIn("context budget", pending["reason"])
        self.assertIsNone(pending["draft"])
        self.assertNotIn("body_review", pending)
        self.assertEqual(result["functions"]["b"]["body_review"]["status"], "approved")
        self.assertEqual(self.run_stage(resume=True), result)

    def test_revisions_only_rewrite_the_rejected_body(self):
        for name, target in (("a", "b"), ("b", "c"), ("c", "a")):
            self.source(name, f"int {name}(void) {{ return {target}(); }}")
            self.edge(name, target)
        self.prepare(["a"])
        obligation = {"case": "default", "guarantee": "resource is returned", "missing": "source evidence"}

        def factory(role, ident):
            original = self.factory(role, ident)

            def model(messages, timeout):
                data = json.loads(messages[1]["content"])
                response = json.loads(original(messages, timeout))
                kind = data["task"]["kind"]
                if kind == "review_body" and ident == "b" and data["drafts"]["b"]["purpose"] == "fixture":
                    row, = response["report"]["functions"]
                    row.update(status="blocked", reason="missing a case", open_obligations=[obligation])
                if kind == "revise_body":
                    self.assertEqual(ident, "b")
                    self.assertEqual(data["findings"]["open_obligations"], [obligation])
                    draft, = response["report"]["functions"]
                    draft["purpose"] = "revised body"
                return json.dumps(response)
            return model

        result = run(stage1_result=self.input, output=self.output, model_factory=factory, max_revisions=1)
        self.assertEqual(self.writes, [("a",), ("b",), ("b",), ("c",)])
        self.assertEqual(result["functions"]["a"]["draft"]["purpose"], "fixture")
        self.assertEqual(result["functions"]["b"]["draft"]["purpose"], "revised body")
        self.assertEqual(result["functions"]["b"]["body_review"]["open_obligations"], [])
        self.assertEqual(result["status"], "completed")

    def test_reuse_conflict_keeps_independent_result(self):
        self.source("entry", "int entry(void) { return ref(); }")
        self.source("independent", "int independent(void) { return 0; }")
        self.source("ref", "int ref(void);", "proven", False)
        self.edge("entry", "ref")
        self.prepare()
        contract = self.root / "contract.txt"
        contract.write_text("existing contract\n")
        declaration = self.root / "contracts.json"
        declaration.write_text(json.dumps({"ref": {"path": "contract.txt", "start": 1, "end": 1}}))
        self.conflict.add("ref")
        result = self.run_stage(reuse_contracts=declaration)
        self.assertEqual(result["status"], "partial")
        self.assertEqual(result["functions"]["entry"]["status"], "approved")
        self.assertEqual(result["functions"]["entry"]["body_review"]["status"], "approved")
        self.assertEqual(result["functions"]["independent"]["status"], "approved")

    def test_legacy_checkpoint_is_readable_and_preserved_on_resume_attempt(self):
        from stage3.evidence import load_evidence

        self.source("entry", "int entry(void) { return 0; }")
        self.prepare(["entry"])
        self.output.mkdir()
        file = self.output / "stage2.json"
        legacy = {"schema_version": 1, "stage1_result": str(self.input), "functions": {}, "calls": {},
                  "external_materials": {}, "identity": {"stage1_sha256": sha256(self.input)}}
        original = json.dumps(legacy)
        file.write_text(original)
        self.assertEqual(load_evidence(file).stage2, legacy)
        with self.assertRaisesRegex(ValueError, "use a new run directory"):
            self.run_stage(resume=True)
        self.assertEqual(file.read_text(), original)

    @unittest.skipUnless(os.environ.get("LST_RUN_GRAPH_TESTS") == "1", "requires pinned graph backend")
    def test_real_stage1_handoff_for_entries(self):
        target = self.root / "actual"
        target.mkdir()
        source = target / "actual.c"
        source.write_text("int leaf(int x) { return x; }\n"
                          "int entry(int x) { return leaf(x); }\n"
                          "int out_of_scope(void) { return leaf(1); }\n")
        database = self.root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(target), "file": str(source),
                                        "arguments": ["cc", "-c", str(source)]}]))
        upstream = self.root / "actual-run"
        deps = os.environ.get("LST_DEPS_ROOT", Path(__file__).resolve().parents[1])
        stage1 = analyze(target=target, compile_commands=database, output=upstream,
                         configuration="Linux x86_64", entries=["entry"], deps_root=deps)
        self.input = upstream / "stage1.json"
        result = self.run_stage()
        self.assertEqual(result["status"], "completed")
        self.assertEqual({stage1["graph"]["nodes"][ident]["name"] for ident in result["functions"]},
                         {"entry", "leaf"})
        self.assertEqual(len(result["calls"]), 1)

    def test_resume_refuses_changed_source(self):
        self.source("entry", "int entry(void) { return 0; }")
        self.prepare()
        self.run_stage()
        self.writes.clear()
        self.assertEqual(self.run_stage(resume=True)["status"], "completed")
        self.assertEqual(self.writes, [])
        (self.project / "target/entry.c").write_text("int entry(void) { return 1; }\n")
        with self.assertRaisesRegex(ValueError, "snapshot file changed"):
            self.run_stage(resume=True)


if __name__ == "__main__":
    unittest.main()
