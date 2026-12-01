"""The physical stage-one format preserves the logical graph and raw file identity."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from stage1.inputs import sha256
from stage1.result import load_stage1, pack_stage1, read_stage1, write_stage1


class StageOneResultTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "stage1.json"
        self.a = {"library": "target", "path": "src/共享.c"}
        self.b = {"library": "reuse", "path": "src/共享.c"}
        self.c = {"library": "target", "path": "src/other.c"}
        self.result = {
            "schema_version": 1, "status": "analysis_completed",
            "graph": {
                "nodes": {
                    "first": {"translation_units": [self.a, self.b, self.c, self.a]},
                    "same": {"translation_units": [dict(reversed(list(self.a.items()))), self.b, self.c, self.a]},
                    "different": {"translation_units": [self.c, self.b, self.a]},
                    "empty": {"translation_units": []},
                    "missing": {"status": "reference_declaration"},
                },
                "edges": {"edge": {"caller": "first", "callee": "missing"}},
            },
            "coverage": {"translation_units": [{**self.a, "status": "parsed"}]},
            "provenance": {"raw_graph": "raw-graph.json"},
        }

    def test_packed_and_legacy_reads_preserve_sequence_and_share_groups(self):
        original = deepcopy(self.result)
        write_stage1(self.path, self.result)
        data = self.path.read_text()
        self.assertEqual(len(data.splitlines()), 1)
        self.assertEqual(self.result, original)
        physical = json.loads(data)
        self.assertEqual(physical["schema_version"], 2)
        graph = physical["graph"]
        self.assertEqual(graph["translation_units"], [self.a, self.b, self.c])
        self.assertEqual(graph["translation_unit_groups"], [[0, 1, 2, 0], [2, 1, 0], []])
        self.assertEqual(graph["nodes"]["same"], {"translation_unit_group": 0})
        self.assertEqual(graph["nodes"]["empty"], {"translation_unit_group": 2})
        self.assertNotIn("translation_unit_group", graph["nodes"]["missing"])
        digest = sha256(self.path)
        packed, returned = read_stage1(self.path, expected_sha256=digest)
        self.assertEqual(returned, digest)

        old_path = self.path.with_name("legacy.json")
        old_path.write_text(json.dumps(original, indent=2))
        legacy, legacy_digest = read_stage1(old_path)
        self.assertNotEqual(digest, legacy_digest)
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            load_stage1(old_path, expected_sha256=digest)
        for decoded in (packed, legacy):
            self.assertEqual(decoded, original)
            self.assertEqual(json.loads(json.dumps(decoded)), original)
            nodes = decoded["graph"]["nodes"]
            group = nodes["first"]["translation_units"]
            self.assertIs(group, nodes["same"]["translation_units"])
            self.assertIs(group[0], group[3])
            self.assertIs(group[0], nodes["different"]["translation_units"][2])
            self.assertIsNot(group, nodes["different"]["translation_units"])
            with self.assertRaises(TypeError):
                group.append(self.a)
            with self.assertRaises(TypeError):
                group[0]["path"] = "different.c"

    def test_missing_or_mixed_version_fields_and_invalid_references(self):
        cases = {
            "legacy with tables": ("schema_version 1", {"version": 1}),
            "compact missing table": ("translation unit tables", {"table": None}),
            "compact missing groups": ("translation unit tables", {"groups": None}),
            "group not array": ("group must be an array", {"groups": [{}]}),
            "unit negative": ("invalid stage-one translation unit reference", {"groups": [[-1]]}),
            "unit out of range": ("invalid stage-one translation unit reference", {"groups": [[3]]}),
            "boolean unit": ("invalid stage-one translation unit reference", {"groups": [[True]]}),
            "group out of range": ("invalid stage-one translation unit group reference", {"ref": 3}),
            "inline in compact": ("must reference", {"inline": True}),
            "future version": ("schema_version 1 or 2", {"version": 3}),
            "boolean version": ("schema_version 1 or 2", {"version": True}),
        }
        for name, (error, changes) in cases.items():
            with self.subTest(name=name):
                result = pack_stage1(self.result)
                graph = result["graph"]
                node = graph["nodes"]["first"]
                if "version" in changes:
                    result["schema_version"] = changes["version"]
                if "table" in changes:
                    graph["translation_units"] = changes["table"]
                if "groups" in changes:
                    graph["translation_unit_groups"] = changes["groups"]
                if "ref" in changes:
                    node["translation_unit_group"] = changes["ref"]
                if "inline" in changes:
                    node["translation_units"] = [self.a]
                self.path.write_text(json.dumps(result))
                with self.assertRaisesRegex(ValueError, error):
                    load_stage1(self.path)

        unsupported = deepcopy(self.result)
        unsupported["graph"]["nodes"]["missing"]["translation_unit_group"] = 0
        self.path.write_text(json.dumps(unsupported))
        with self.assertRaisesRegex(ValueError, "tables are missing"):
            load_stage1(self.path)
