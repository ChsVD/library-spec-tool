"""Exercise the new pipeline with fixed model actions through its normal entry."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

from stage1.graph import compute_scope
from stage1.inputs import sha256
from stage1.result import load_stage1, write_stage1
from stage2.inputs import digest
from stage2.pipeline import run
from stage2.result import function_draft, read_stage2
from stage3.__main__ import run as run_offline
from stage3.evidence import load_evidence
from stage3.offline import import_needs


def finish(report):
    return json.dumps({"tool": "finish", "report": report})


class PipelineTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.stage1 = self.root / "graph/stage1.json"
        self.source = self.stage1.parent / "project/target"
        self.source.mkdir(parents=True)
        self.output = self.root / "specs"
        self.nodes, self.edges = {}, {}
        self.events = []
        self.reviews = {}
        self.interrupt = None
        self.slow = None
        self.common_need = None

    def define(self, ident, lines):
        path = self.source / f"{ident}.c"
        path.write_text("\n".join(lines) + "\n")
        self.nodes[ident] = {"id": ident, "name": ident, "symbol": ident, "type": "int(void)",
                             "library": "target", "status": "definition", "linkage": "external",
                             "source": {"path": path.name, "line": 1, "column": 1, "end_line": len(lines)}}

    def edge(self, caller, callee, *lines):
        source = (self.source / f"{caller}.c").read_text().splitlines()
        self.edges[caller + "->" + callee] = {"caller": caller, "callee": callee, "callsites": [
            {"path": caller + ".c", "line": line, "column": source[line - 1].index(callee + "(") + 1,
             "kind": "direct", "evidence": "fixture", "site_id": f"{caller}-{line}"} for line in lines]}

    def snapshot(self):
        graph = {"nodes": self.nodes, "edges": self.edges, "external_calls": [], "analysis_gaps": []}
        self.stage1.write_text(json.dumps({
            "schema_version": 1, "status": "analysis_completed", "configuration": "fixture",
            "libraries": {"target": {"snapshot_root": "project/target"}},
            "graph": graph, "scope": compute_scope(graph, ["entry"]), "coverage": {"translation_units": []},
            "provenance": {"snapshot_files": [{"path": "target/" + path.name, "sha256": sha256(path)}
                                              for path in sorted(self.source.glob("*.c"))]},
        }))

    def test_bad_discovery_coverage_can_be_corrected_in_serial_and_parallel(self):
        self.define("entry", ["int entry(void) { return 1; }"])
        self.snapshot()
        invalid = (["complete"], [], "complete", "", None, False, 1, {},
                   {"status": []}, {"status": "complete"},
                   {"status": "complete", "evidence": ["body"], "reason": []})
        for workers in (1, 2):
            for index, value in enumerate(invalid):
                with self.subTest(workers=workers, value=value):
                    counts = []
                    def factory(role, ident):
                        normal = self.factory(role, ident)
                        def model(messages, *, timeout):
                            if role == "edge":
                                counts.append(1)
                                if len(counts) == 1:
                                    return finish({"function_coverage": value})
                                response = json.loads(messages[-1]["content"])
                                self.assertIn("error", response)
                            return normal(messages, timeout=timeout)
                        return model
                    state = run(stage1_result=self.stage1, output=self.root / f"correct-{workers}-{index}",
                                model_factory=factory, workers=workers)
                    self.assertEqual(len(counts), 2)
                    self.assertEqual(state["run"]["phase"], "done")

    def test_repeated_bad_discovery_coverage_pauses_and_resumes(self):
        self.define("entry", ["int entry(void) { return 1; }"])
        self.snapshot()
        for workers in (1, 2):
            with self.subTest(workers=workers):
                output = self.root / f"bad-{workers}"
                calls = []
                def factory(role, ident):
                    def model(messages, *, timeout):
                        self.assertEqual(role, "edge")
                        calls.append(1)
                        return finish({"function_coverage": ["complete"]})
                    return model
                state = run(stage1_result=self.stage1, output=output, model_factory=factory, workers=workers)
                self.assertEqual(len(calls), 3)
                self.assertEqual(state["run"]["phase"], "paused")
                saved = json.loads((output / "stage2.json").read_text())
                self.assertEqual(saved["run"]["phase"], "paused")
                restored = run(stage1_result=self.stage1, output=output, model_factory=self.factory,
                               workers=workers, resume=True)
                self.assertEqual(restored["run"]["phase"], "done")


    def factory(self, role, ident):
        def model(messages, *, timeout):
            packet = json.loads(messages[1]["content"])
            kind = packet["task"]["kind"]
            self.events.append((kind, ident, packet))
            if self.interrupt == (kind, ident):
                raise KeyboardInterrupt
            if self.slow == (kind, ident):
                time.sleep(timeout + 1)
            if role == "edge":
                return finish({"function_coverage": {"status": "complete", "evidence": ["body"]}})
            drafted = {"signature": f"int {ident}(void)", "pre_condition": "fixture condition",
                       "post_condition": "correct bytes" if kind == "revise" else "returns normally"}
            if kind == "write":
                needs = []
                if ident == self.common_need:
                    needs = [{"kind": "definition", "use": "result", "need": "fixture definition",
                              "evidence": [{k: packet["source"][k] for k in ("path", "start", "end")}]}]
                return finish({"spec": drafted, "common_needs": needs,
                               "supplies": [{"call_ids": [key], "condition": str(packet["outgoing"][key]["location"]["line"]),
                                             "available": "input", "needed": "16 writable bytes"}
                                            for key in packet["required_call_ids"]]})
            if kind == "revise":
                return finish({"spec": drafted})
            result = self.reviews.get(ident, "approved") if packet["spec"]["post_condition"] != "correct bytes" else "approved"
            review = {"tag": packet["task"]["tag"], "status": result}
            if result != "approved":
                review["reason"] = "On a legal fixture path the result violates the necessary postcondition."
            if result == "revise":
                review["feedback"] = [{"kind": "own_spec", "target_function_id": ident, "call_ids": []}]
            return finish({"results": {ident: review}})
        return model

    def run_stage(self, **options):
        return run(stage1_result=self.stage1, output=self.output, model_factory=self.factory, workers=1, **options)

    def test_restart_from_frozen_keeps_graph_and_starts_all_drafts_again(self):
        self.define("entry", ["int entry(void) { return 1; }"])
        self.snapshot()
        first = self.run_stage()
        original = self.output / "stage2.json"
        self.output = self.root / "new-specs"
        self.events.clear()
        second = self.run_stage(from_frozen=original)
        self.assertEqual(first["run"]["graph_sha256"], second["run"]["graph_sha256"])
        self.assertEqual(first["records"].keys(), second["records"].keys())
        self.assertEqual([kind for kind, _, _ in self.events], ["write", "review"])
        self.assertEqual(second["run"]["frozen_source_sha256"], sha256(original))

    def test_stages_two_and_three_accept_both_stage_one_formats(self):
        self.define("entry", ["int entry(void) { return 0; }"])
        units = [{"library": "target", "path": name} for name in ("a.c", "b.c")]
        self.nodes["entry"]["translation_units"] = units
        for unit in units:
            (self.source / unit["path"]).write_text("/* compilation context fixture */\n")
        self.snapshot()
        logical = load_stage1(self.stage1)
        database = self.source.parent / "compile_commands.json"
        compilation = []
        for unit, mode in zip(units, ("gnu11", "gnu17")):
            path = self.source / unit["path"]
            compilation.append({"file": str(path), "arguments": ["clang", "-std=" + mode, "-c", str(path)]})
        database.write_text(json.dumps(compilation))
        logical["provenance"]["snapshot_files"].append({"path": "compile_commands.json", "sha256": sha256(database)})
        self.stage1.write_text(json.dumps(logical, indent=2))
        compact = self.stage1.with_name("compact.json")
        write_stage1(compact, logical)
        self.common_need = "entry"
        outputs = []

        for path in (self.stage1, compact):
            with self.subTest(path=path.name):
                output = self.root / path.stem
                self.events.clear()
                state = run(stage1_result=path, output=output, model_factory=self.factory, workers=1)
                self.assertEqual(state["identity"]["stage1_sha256"], sha256(path))
                outputs.append({key: state[key] for key in ("functions", "scope", "calls")})
                writer = next(packet for kind, _, packet in self.events if kind == "write")
                profiles = writer["compile_arguments"]
                self.assertEqual(profiles["profile_count"], 2)
                self.assertEqual(profiles["translation_unit_count"], 2)
                handoff = load_evidence(output / "stage2.json")
                self.assertEqual(handoff.stage1["graph"]["nodes"]["entry"]["translation_units"], units)
                need_id, = handoff.needs
                evidence = handoff.for_need(need_id)
                args = evidence["compile_arguments"]
                self.assertIn("-std=gnu11", args["project/target/a.c"])
                self.assertIn("-std=gnu17", args["project/target/b.c"])

        self.assertEqual(*outputs)
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            load_evidence(self.root / "compact/stage2.json", stage1_result=self.stage1)

    def test_frozen_graph_omits_confirmed_noncall_from_writer_and_preserves_neighbor(self):
        self.define("entry", ["void entry(void) {", "    HOOK(); cb();", "}"])
        self.snapshot()
        snapshot = json.loads(self.stage1.read_text())
        for column, site in [(5, "hook"), (13, "callback")]:
            location = {"path": "entry.c", "line": 2, "column": column, "site_id": site}
            snapshot["graph"]["analysis_gaps"].append({"caller": "entry", "location": location})
        self.stage1.write_text(json.dumps(snapshot))
        discovery = {"sites": {"hook": {"status": "no_call", "location": {
            "path": "project/target/entry.c", "line": 2, "column": 5}}},
            "proposals": [], "gaps": [], "function_coverage": {"status": "complete"}}
        with patch("stage2.discovery.discover", return_value=discovery):
            state = self.run_stage()
        self.assertEqual([row["location"]["column"] for row in state["calls"].values()], [13])
        self.assertEqual([row["location"]["site_id"] for row in state["analysis_gaps"]], ["callback"])
        writer = next(packet for kind, _, packet in self.events if kind == "write")
        self.assertEqual(writer["required_call_ids"], list(state["calls"]))
        self.assertEqual(state["accepted_edges"], {})

    def test_partial_callback_target_and_open_site_survive_handoff(self):
        self.define("entry", ["void entry(void (*cb)(void)) {", "    cb();", "}"])
        self.define("leaf", ["void leaf(void) {}"])
        self.snapshot()
        snapshot = json.loads(self.stage1.read_bytes())
        loc = {"path": "entry.c", "line": 2, "column": 5, "site_id": "callback"}
        snapshot["graph"]["analysis_gaps"].append({"caller": "entry", "location": loc})
        self.stage1.write_text(json.dumps(snapshot))
        proposal = {**loc, "path": "project/target/entry.c", "caller": "entry", "callee": "leaf",
                    "binding_kind": "indirect_bound", "reason": "one known callback"}
        found = {"proposals": [proposal], "sites": {"callback": {"status": "partial"}},
                 "gaps": [], "function_coverage": {"status": "complete"}}
        with patch("stage2.discovery.discover", side_effect=[found, {"proposals": [], "sites": {}, "gaps": []}]):
            state = self.run_stage()
        restored, _ = read_stage2(self.output / "stage2.json")
        self.assertEqual(restored, state)
        self.assertEqual(list(restored["accepted_edges"].values()), [proposal])
        self.assertEqual({(c["caller"], c["callee"]) for c in restored["calls"].values()},
                         {("entry", "leaf"), ("entry", None)})
        self.assertEqual(restored["analysis_gaps"], snapshot["graph"]["analysis_gaps"])

    def test_freeze_then_merge_multiple_supplies_and_only_revise_callee(self):
        self.define("entry", ["int entry(void) {", "    left();", "    return right();", "}"])
        self.define("left", ["int left(void) {", "    bottom();", "    return bottom();", "}"])
        self.define("right", ["int right(void) {", "    return bottom();", "}"])
        self.define("bottom", ["int bottom(void) { return 0; }"])
        self.edge("entry", "left", 2)
        self.edge("entry", "right", 3)
        self.edge("left", "bottom", 2, 3)
        self.edge("right", "bottom", 2)
        self.snapshot()
        self.common_need = "bottom"
        self.reviews["bottom"] = "revise"
        self.output.mkdir()
        state = self.run_stage()
        kinds = [(kind, ident) for kind, ident, _ in self.events]
        self.assertEqual(kinds[0], ("discover", "entry"))
        self.assertCountEqual(kinds[:4], [("discover", ident) for ident in ("entry", "left", "right", "bottom")])
        first = next(packet for kind, ident, packet in self.events if (kind, ident) == ("write", "bottom"))
        self.assertCountEqual([(row["caller"], row["supply"]["condition"]) for row in first["incoming"].values()],
                              [("left", "2"), ("left", "3"), ("right", "2")])
        self.assertEqual([item for item in kinds if item[0] == "revise"], [("revise", "bottom")])
        self.assertTrue(all(row["status"] == "approved" for row in state["functions"].values()))
        self.assertEqual(state["records"]["bottom"]["spec"]["post_condition"], "correct bytes")
        self.assertNotIn("call_checks", state)
        stage3 = load_evidence(self.output / "stage2.json")
        need, = stage3.needs.values()
        self.assertEqual(need["status"], "approved")
        self.assertEqual(len(need["calls"]), 3)
        self.assertTrue(all(not row["checks"] for row in need["calls"]))
        self.assertEqual(self.run_stage(resume=True), state)

    def test_recursive_group_review_waits_for_peer_and_preserves_local_block(self):
        self.define("entry", ["int entry(void) {", "    return peer();", "}"])
        self.define("peer", ["int peer(void) {", "    return entry();", "}"])
        self.edge("entry", "peer", 2)
        self.edge("peer", "entry", 2)
        self.snapshot()
        self.reviews["peer"] = "blocked"
        original = self.factory
        batch_kinds = []

        def batch_factory(role, lead):
            def model(messages, *, timeout):
                packet = json.loads(messages[1]["content"])
                if "tasks" not in packet:
                    return original(role, lead)(messages, timeout=timeout)
                batch_kinds.append(role)
                self.assertEqual({local["task"]["function_id"] for local in packet["tasks"]}, {"entry", "peer"})
                rows = {}
                for local in packet["tasks"]:
                    task = local["task"]
                    ident = task["function_id"]
                    messages_for_fixture = [messages[0], {**messages[1], "content": json.dumps(local)}]
                    row = json.loads(original(role, ident)(messages_for_fixture, timeout=timeout))["report"]
                    if role == "review":
                        row = row["results"][ident]
                    row["tag"] = task["tag"]
                    if role == "review":
                        self.assertTrue(all(incoming["supply"] for incoming in local["incoming"].values()))
                    rows[ident] = row
                return finish({"results": rows})
            return model

        self.factory = batch_factory
        state = self.run_stage()
        self.assertEqual(batch_kinds, ["write", "review"])
        self.assertEqual(state["records"]["entry"]["status"], "approved")
        self.assertEqual(state["functions"]["entry"]["status"], "conditional")
        self.assertEqual(state["functions"]["peer"]["status"], "blocked")
        self.assertEqual(state["status"], "partial")

    def test_resume_skips_discovery_and_keeps_supplies_after_interruption(self):
        self.define("entry", ["int entry(void) {", "    return peer();", "}"])
        self.define("peer", ["int peer(void) { return 0; }"])
        self.edge("entry", "peer", 2)
        self.snapshot()
        self.interrupt = ("review", "entry")
        with self.assertRaises(KeyboardInterrupt):
            self.run_stage()
        recorded, _ = read_stage2(self.output / "stage2.json")
        self.assertEqual(recorded["run"]["phase"], "writing")
        self.assertEqual(recorded["run"]["inflight"], [])
        self.interrupt = None
        self.events.clear()
        result = self.run_stage(resume=True)
        self.assertNotIn("discover", [kind for kind, _, _ in self.events])
        self.assertEqual(recorded["run"]["graph_sha256"], result["run"]["graph_sha256"])
        self.assertEqual(result["records"]["entry"]["supplies"], recorded["records"]["entry"]["supplies"])

    def test_revised_spec_and_fixed_supplies_survive_interruption_without_duplicate_body(self):
        self.define("entry", ["int entry(void) {", "    return helper();", "}"])
        self.define("helper", ["int helper(void) { return 0; }"])
        self.edge("entry", "helper", 2)
        self.snapshot()
        self.common_need = "entry"
        self.reviews["entry"] = "revise"
        original = self.factory

        def interrupt_after_revision(role, ident):
            inner = original(role, ident)

            def model(messages, *, timeout):
                packet = json.loads(messages[1]["content"])
                if (ident == "entry" and packet["task"]["kind"] == "review"
                        and packet["spec"]["post_condition"] == "correct bytes"):
                    raise KeyboardInterrupt
                return inner(messages, timeout=timeout)
            return model

        self.factory = interrupt_after_revision
        with self.assertRaises(KeyboardInterrupt):
            self.run_stage()
        path = self.output / "stage2.json"
        frozen, file_hash = read_stage2(path)
        self.assertEqual(file_hash, sha256(path))
        self.assertEqual(frozen["schema_version"], 4)
        self.assertEqual(frozen["checkpoint_version"], 4)
        physical = json.loads(path.read_bytes())
        self.assertTrue({"scope", "calls", "analysis_gaps", "accepted_edges"}.isdisjoint(physical))
        saved = path.read_text()
        self.assertEqual(saved.count('"correct bytes"'), 1)
        self.assertEqual(saved.count('"16 writable bytes"'), 1)
        row = frozen["records"]["entry"]
        self.assertEqual(row["spec"]["post_condition"], "correct bytes")
        self.assertEqual(row["spec_version"], digest(row["spec"]))
        previous_version, = row["previous_specs"]
        self.assertEqual(row["previous_specs"][previous_version]["post_condition"], "returns normally")
        self.assertEqual(row["reviews"][row["current_review_id"]]["spec_version"], previous_version)
        self.assertEqual(next(iter(row["reviews"].values()))["spec_version"], previous_version)
        self.assertNotIn("spec", next(iter(row["reviews"].values())))
        self.assertTrue({"draft", "candidate"}.isdisjoint(row))
        self.assertTrue({"draft", "spec", "supplies"}.isdisjoint(frozen["functions"]["entry"]))

        self.factory = original
        self.events.clear()
        state = self.run_stage(resume=True)
        self.assertNotIn(("revise", "entry"), [(kind, ident) for kind, ident, _ in self.events])
        self.assertNotIn(("write", "entry"), [(kind, ident) for kind, ident, _ in self.events])
        revised = state["records"]["entry"]
        self.assertEqual(revised["reviews"][revised["current_review_id"]]["spec_version"], revised["spec_version"])
        self.assertEqual(revised["supplies"], row["supplies"])
        review = next(data for kind, ident, data in self.events if (kind, ident) == ("review", "entry"))
        self.assertEqual(review["spec"], revised["spec"])
        self.assertEqual(review["fixed_supplies"], revised["supplies"])

        legacy = {**state, "schema_version": 1, "checkpoint_version": 1, "functions": {
            ident: {**function, "draft": function_draft(state, ident)}
            for ident, function in state["functions"].items()}}
        legacy_path = self.output / "legacy.json"
        legacy_path.write_text(json.dumps(legacy, indent=2))
        new_evidence, old_evidence = load_evidence(path), load_evidence(legacy_path)
        self.assertEqual(new_evidence.needs, old_evidence.needs)
        self.assertEqual(import_needs(state), import_needs(legacy))
        need_id, = new_evidence.needs
        self.assertEqual(new_evidence.for_need(need_id), old_evidence.for_need(need_id))

        project = Path(__file__).resolve().parents[1]
        fixture = json.loads((project / "tests/fixtures/stage3-simplex-review.json").read_text())
        fixture.update(function="entry", location=new_evidence.needs[need_id]["calls"][0]["site"]["location"])
        reference = project / "example/minimal-simplex/references/fme/Rocq/fme_gmp_lib.v"
        new_offline = run_offline(path, reference, fixture)
        old_offline = run_offline(legacy_path, reference, fixture)
        self.assertEqual(new_offline.pop("identity")["stage2_sha256"], sha256(path))
        self.assertEqual(old_offline.pop("identity")["stage2_sha256"], sha256(legacy_path))
        self.assertEqual(new_offline, old_offline)

        corrupted = json.loads(path.read_text())
        next(iter(corrupted["records"]["entry"]["reviews"].values()))["spec_version"] = "missing version"
        self.output = self.root / "corrupted"
        self.output.mkdir()
        corrupted_path = self.output / "stage2.json"
        corrupted_path.write_text(json.dumps(corrupted, indent=2))
        before = corrupted_path.read_bytes()
        self.events.clear()
        with self.assertRaisesRegex(ValueError, "review references an unknown spec"):
            self.run_stage(resume=True)
        self.assertEqual(self.events, [])
        self.assertEqual(corrupted_path.read_bytes(), before)

    def test_unchanged_and_previously_rejected_revisions_do_not_duplicate_specs(self):
        self.define("entry", ["int entry(void) { return 0; }"])
        self.snapshot()
        original = self.factory

        for revisit in (False, True):
            with self.subTest(revisit=revisit):
                self.output = self.root / ("revisit" if revisit else "unchanged")
                revisions = 0

                def factory(role, ident):
                    inner = original(role, ident)

                    def model(messages, *, timeout):
                        nonlocal revisions
                        packet = json.loads(messages[1]["content"])
                        kind = packet["task"]["kind"]
                        if kind == "review":
                            return finish({"results": {ident: {"tag": packet["task"]["tag"],
                                "status": "revise", "reason": "update result for fixture requirement",
                                "feedback": [{"kind": "own_spec", "target_function_id": ident, "call_ids": []}]}}})
                        if kind == "revise":
                            revisions += 1
                            body = packet["spec"]
                            if revisions == 1:
                                body["post_condition"] = "correct bytes"
                            elif revisit:
                                body["post_condition"] = "returns normally"
                            return finish({"spec": body})
                        return inner(messages, timeout=timeout)
                    return model

                self.factory = factory
                state = self.run_stage(max_revisions=2)
                row = state["records"]["entry"]
                self.assertEqual(row["spec"]["post_condition"], "returns normally" if revisit else "correct bytes")
                self.assertEqual(len(row["previous_specs"]), 1)
                self.assertNotIn(row["spec_version"], row["previous_specs"])
                self.assertTrue(all("spec" not in rejected for rejected in row["reviews"].values()))
                self.assertEqual(row["reviews"][row["current_review_id"]]["spec_version"], row["spec_version"])
                self.assertEqual(state["functions"]["entry"]["status"], "conditional")
                self.assertEqual(read_stage2(self.output / "stage2.json")[0], state)

    def test_source_discovery_through_entry_admits_a_new_target(self):
        self.define("entry", ["int entry(void) {", "    return leaf();", "}"])
        self.define("leaf", ["int leaf(void) { return 0; }"])
        self.snapshot()
        fallback = self.factory

        def factory(role, ident):
            def model(messages, *, timeout):
                if (role, ident) != ("edge", "entry"):
                    return fallback(role, ident)(messages, timeout=timeout)
                packet = json.loads(messages[1]["content"])
                self.assertEqual(packet["known_calls"], [])
                site_id, = packet["open_sites"]
                self.assertEqual(packet["definition_candidates"]["leaf"]["name"], "leaf")
                path = packet["source"]["path"]
                connection = {"path": path, "start": 2, "end": 2}
                hint = packet["source_hints"][0]
                return finish({
                    "source_candidates": [{"site_id": site_id, "callee": "leaf", "binding_kind": "direct",
                                           "condition": "on entry", "reason": "visible direct call",
                                           "binding_evidence": [connection], "evidence": [connection,
                                               {k: hint[k] for k in ("path", "start", "end")}]}],
                    "site_results": [{"site_id": site_id, "status": "complete", "reason": "direct",
                                      "evidence": [connection]}],
                    "function_coverage": {"status": "complete", "evidence": ["body"]},
                })
            return model

        self.factory = factory
        with patch("stage2.discovery.source_syntax", side_effect=lambda path, _: (
                ([[2, 12, "leaf"]] if path.name == "entry.c" else []), [])):
            state = self.run_stage()
        self.assertEqual(set(state["functions"]), {"entry", "leaf"})
        proposed, = state["accepted_edges"].values()
        self.assertEqual((proposed["caller"], proposed["callee"]), ("entry", "leaf"))
        self.assertEqual(state["functions"]["leaf"]["status"], "approved")

    def test_written_builtin_binding_is_reused_during_review_and_revision(self):
        self.define("entry", ["int entry(void) { return 0; }"])
        self.snapshot()
        self.reviews["entry"] = "revise"
        binding = {"rules": {"digest": {"operations": {"op": {"requires": "x", "ensures": "y"}}}},
                   "calls": {"one": {"status": "matched", "version": 3}}, "gaps": []}
        with patch("stage2.pipeline.BuiltinContracts.collect", return_value=binding) as collect:
            result = self.run_stage()
        self.assertEqual(collect.call_count, 1)
        self.assertEqual([packet["builtins"] for kind, _, packet in self.events if kind != "discover"],
                         [binding, binding, binding, binding])
        self.assertEqual(result["records"]["entry"]["builtin"], binding)

    def test_resume_rejects_changed_consulted_function_source(self):
        self.define("entry", ["int entry(void) { return 0; }"])
        self.snapshot()
        self.run_stage()
        checkpoint = self.output / "stage2.json"
        unchanged = checkpoint.read_bytes()
        (self.source / "entry.c").write_text("int entry(void) { return 1; }\n")
        with self.assertRaisesRegex(ValueError, "pinned material changed"):
            self.run_stage(resume=True)
        self.assertEqual(checkpoint.read_bytes(), unchanged)

    def test_capped_scope_only_reports_missing_supply_from_admitted_callers(self):
        self.define("entry", ["int entry(void) {", "    available();", "    return stalled();", "}"])
        self.define("available", ["int available(void) {", "    return bottom();", "}"])
        self.define("stalled", ["int stalled(void) {", "    return bottom();", "}"])
        self.define("bottom", ["int bottom(void) {", "    return outside();", "}"])
        self.define("outside", ["int outside(void) {", "    return bottom();", "}"])
        self.edge("entry", "available", 2)
        self.edge("entry", "stalled", 3)
        self.edge("available", "bottom", 2)
        self.edge("stalled", "bottom", 2)
        self.edge("bottom", "outside", 2)
        self.edge("outside", "bottom", 2)
        self.snapshot()
        self.common_need = "bottom"
        self.slow = ("write", "stalled")

        state = self.run_stage(stop_after_functions=4, first_draft_seconds=1.0)

        self.assertEqual(set(state["records"]), {"entry", "available", "stalled", "bottom"})
        incoming = {site["caller"]: key for key, site in state["calls"].items() if site["callee"] == "bottom"}
        self.assertEqual(incoming.keys(), {"available", "stalled", "outside"})
        for kind in ("write", "review"):
            packet = next(packet for action, ident, packet in self.events if (action, ident) == (kind, "bottom"))
            self.assertEqual(packet["incoming"].keys(), {incoming["available"], incoming["stalled"]})
            self.assertIsNotNone(packet["incoming"][incoming["available"]]["supply"])
            missing = packet["incoming"][incoming["stalled"]]
            self.assertIsNone(missing["supply"])
            self.assertIn("missing", missing)
        self.assertTrue(state["records"]["stalled"]["first_draft_expired"])
        self.assertEqual(state["functions"]["bottom"]["unverified_dependencies"], [incoming["stalled"]])
        need, = load_evidence(self.output / "stage2.json").needs.values()
        self.assertEqual(need["unverified_dependencies"], [incoming["stalled"]])

    def test_first_draft_timeout_does_not_block_downstream_write(self):
        self.define("entry", ["int entry(void) {", "    return peer();", "}"])
        self.define("peer", ["int peer(void) { return 0; }"])
        self.edge("entry", "peer", 2)
        self.snapshot()
        self.slow = ("write", "entry")
        state = self.run_stage(first_draft_seconds=1.0)
        self.assertTrue(state["records"]["entry"]["first_draft_expired"])
        self.assertEqual(state["records"]["entry"]["spent_seconds"], 1)
        self.assertEqual(state["functions"]["entry"]["status"], "pending")
        self.assertEqual(state["functions"]["peer"]["status"], "approved")
        packet = next(packet for kind, ident, packet in self.events if (kind, ident) == ("write", "peer"))
        parent, = packet["incoming"].values()
        self.assertIsNone(parent["supply"])
        self.assertEqual(parent["caller"], "entry")
        self.assertIn("missing", parent)


    def test_runtime_classification_distinguishes_model_failure_format_and_timeout(self):
        self.define("entry", ["int entry(void) { return 0; }"])
        self.snapshot()
        original = self.factory
        for failure, expected in [(RuntimeError("service unavailable"), "model_request_failure"),
                                  (TimeoutError("service timeout"), "timeout"),
                                  (None, "submission_format")]:
            with self.subTest(expected=expected):
                self.output = self.root / expected
                def factory(role, ident):
                    inner = original(role, ident)
                    def model(messages, *, timeout):
                        if role == "review":
                            if failure is not None:
                                raise failure
                            packet = json.loads(messages[1]["content"])
                            return finish({"results": {ident: {"tag": packet["task"]["tag"],
                                "status": "approved", "evidence": "obsolete field"}}})
                        return inner(messages, timeout=timeout)
                    return model
                self.factory = factory
                state = self.run_stage()
                self.assertEqual(state["run"]["phase"], "paused")
                self.assertEqual(set(state["run"]["runtime_counts"]), {expected})
                if expected == "submission_format":
                    self.assertEqual(state["run"]["runtime_counts"][expected], 3)
                    error, = state["records"]["entry"]["submission_errors"].values()
                    self.assertIn("evidence", error["error"])


    def test_worker_process_delivers_partial_results_before_final_aggregate(self):
        from stage2.pipeline import execute_batch
        def scripted(*args, on_partial=None):
            on_partial({"partial": True, "values": {"accepted": {}}, "seconds": 0})
            return {"values": {"accepted": {}}, "seconds": 0.01}
        arguments = [([{"kind": "review"}], None, None, None, None, None, 2, None, 2)] * 2
        deliveries = []
        with patch("stage2.pipeline.perform", side_effect=scripted):
            execute_batch(arguments, lambda index, result: deliveries.append((index, result)))
        for index in (0, 1):
            results = [result for received, result in deliveries if received == index]
            self.assertEqual(len(results), 2)
            self.assertTrue(results[0]["partial"])
            self.assertNotIn("partial", results[1])


if __name__ == "__main__":
    unittest.main()
