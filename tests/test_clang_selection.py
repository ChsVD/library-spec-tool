import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from stage1.backend import resolve_clang
from stage1.__main__ import main


class ClangSelectionTests(unittest.TestCase):
    def test_default_lookup_override_and_invalid_override(self):
        with TemporaryDirectory() as root:
            root = Path(root)
            default = root / "clang"
            selected = root / "custom clang"
            for path in (default, selected):
                path.write_text("#!/bin/sh\nexit 0\n")
                path.chmod(0o755)
            with patch.dict(os.environ, {"PATH": str(root), "CLANG_COMMAND": "ignored-legacy-setting"}):
                self.assertEqual(resolve_clang(), str(default))
                self.assertEqual(resolve_clang(selected), str(selected))
                self.assertEqual(resolve_clang("custom clang"), str(selected))
                for invalid in ("", root / "missing"):
                    with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, "Clang executable"):
                        resolve_clang(invalid)
                selected.chmod(0o644)
                with self.assertRaisesRegex(ValueError, "not executable"):
                    resolve_clang(selected)
            with patch.dict(os.environ, {"PATH": str(root / "empty")}):
                with self.assertRaisesRegex(ValueError, "Clang executable"):
                    resolve_clang()

    def test_cli_passes_optional_clang(self):
        with patch("stage1.__main__.analyze", return_value={"status": "analysis_completed",
                                                          "scope": {"function_ids": []}}) as analyze:
            with patch("builtins.print"):
                code = main(["--target", "source", "--compile-commands", "compile_commands.json",
                             "--configuration", "test", "--output", "run", "--clang", "/tools/my clang"])
            self.assertEqual(code, 0)
            self.assertEqual(analyze.call_args.kwargs["clang"], "/tools/my clang")
