import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from stage2_next.builtins import BuiltinContracts, compiler_profile, digest


class BuiltinTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.args = {"project/target/t.c": ["clang", "-std=gnu17", "-O2", "t.c"]}
        self.nodes = {"caller": {"translation_units": [{"library": "target", "path": "t.c"}]}}
        self.provenance = {"clang_version": "test clang", "clang_default_target": "x86_64-pc-linux-gnu",
                           "clang_default_c_mode": "gnu17"}
        self.operation = "__builtin_expect"

    @staticmethod
    def alias(library, path):
        return f"project/{library}/{path}"

    def call(self, name, line, kind="compiler_builtin"):
        return {"caller": "caller", "callee": None, "kind": "external",
                "location": {"path": "project/target/t.c", "line": line},
                "detail": {"kind": kind, "name": name}}

    def publish(self, version, ensures):
        profile = compiler_profile(self.nodes["caller"], self.provenance, self.args, self.alias)
        profile_key = digest(profile)
        ident = "extensions/clang/builtin_expect"
        spec = {"id": ident, "source": "test source",
                "operations": {self.operation: {"requires": "input", "ensures": ensures}}}
        revision = self.root / ident / profile_key / f"v{version}.json"
        revision.parent.mkdir(parents=True, exist_ok=True)
        revision.write_text(json.dumps({"spec": spec, "profile": profile, "version": version}), encoding="utf-8")
        (self.root / "index.json").write_text(json.dumps({
            "bindings": {self.operation: {profile_key: ident}},
            "heads": {ident: {profile_key: {"version": version, "digest": digest(spec)}}}}), encoding="utf-8")
        return spec

    def collect(self, calls, *, ambiguous=()):
        return BuiltinContracts(self.root).collect(calls, self.nodes, self.provenance, self.args, self.alias,
                                                   ambiguous=ambiguous)

    def test_same_rule_deduplicated_and_pinned_after_new_head(self):
        spec = self.publish(1, "first guarantee")
        calls = {"one": self.call(self.operation, 7), "two": self.call(self.operation, 9)}
        pinned = self.collect(calls)
        self.publish(2, "second guarantee")
        latest = self.collect(calls)
        self.assertEqual(pinned["rules"], {digest(spec): spec})
        self.assertEqual({row["version"] for row in pinned["calls"].values()}, {1})
        self.assertEqual({row["version"] for row in latest["calls"].values()}, {2})
        self.assertEqual(pinned["calls"]["two"]["location"]["line"], 9)
        self.assertEqual(pinned["gaps"], [])

    def test_configuration_gap_and_missing_rule_remain_local(self):
        calls = {"known": self.call(self.operation, 7), "missing": self.call("__builtin_other", 9),
                 "ordinary": self.call(self.operation, 10, kind="direct")}
        self.publish(1, "first guarantee")
        result = self.collect(calls, ambiguous=set(self.args))
        self.assertEqual({row["status"] for row in result["calls"].values()}, {"configuration_unknown"})
        self.assertNotIn("ordinary", result["calls"])
        self.args["project/target/t.c"].append("-fwrapv")
        result = self.collect(calls)
        self.assertEqual(result["calls"]["known"]["status"], "configuration_mismatch")
        self.assertEqual(result["calls"]["missing"]["status"], "missing")
        self.assertEqual({gap["call_id"] for gap in result["gaps"]}, {"known", "missing"})


if __name__ == "__main__":
    unittest.main()
