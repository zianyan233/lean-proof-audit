"""Actual legacy duplicate-name ownership regression (trusted synthetic Lean)."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from test_compare import PROJECT, run_cli

LEAN_ENV = os.environ.get("LEANPROOFAUDIT_TEST_LEAN")

@unittest.skipUnless(LEAN_ENV, "actual Lean test requires LEANPROOFAUDIT_TEST_LEAN")
class NativeDuplicateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean = Path(LEAN_ENV)
        if not cls.lean.is_absolute() or not cls.lean.is_file() or not os.access(cls.lean, os.X_OK):
            raise AssertionError("LEANPROOFAUDIT_TEST_LEAN must be an existing absolute executable")
        cls.temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-duplicates-")
        cls.addClassCleanup(cls.temp.cleanup)
        cls.root = Path(cls.temp.name)
        env = os.environ.copy()
        for key in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH"):
            env.pop(key, None)
        env["LEAN_PATH"] = str(cls.root)
        env["LEAN_NUM_THREADS"] = "1"
        env["PATH"] = str(cls.lean.parent) + os.pathsep + env.get("PATH", "")
        for module in ("DuplicateA", "DuplicateB", "DuplicateBundle"):
            src = PROJECT / "tests/fixtures/duplicates" / (module + ".lean")
            shutil.copyfile(src, cls.root / src.name)
            p = subprocess.run([str(cls.lean), "-DwarningAsError=true", "-o", module + ".olean",
                                module + ".lean"], cwd=cls.root, env=env, capture_output=True,
                               text=True, timeout=45)
            if p.returncode:
                raise AssertionError((module, p.stderr, p.stdout))
            if not (cls.root / (module + ".olean")).is_file():
                raise AssertionError(f"missing built module: {module}")

    def snapshot(self, *modules):
        args = ["snapshot", "--lean", self.lean, "--cwd", self.root, "--lean-path", self.root]
        for module in modules:
            args.extend(("--module", module))
        return run_cli(*args)

    def test_actual_unambiguous_owner_and_merged_duplicate_are_not_equated(self):
        p = self.snapshot("DuplicateA")
        self.assertEqual(p.returncode, 0, (p.stdout, p.stderr))
        data = json.loads(p.stdout)
        ds = {d["name"]: d for d in data["declarations"]}
        self.assertEqual(set(ds), {"Shared.t", "aMarker"})
        self.assertEqual(ds["Shared.t"]["axioms"], [])
        self.assertTrue(all(d["module"] == "DuplicateA" for d in ds.values()))
        p = self.snapshot("DuplicateA", "DuplicateBundle")
        self.assertEqual(p.returncode, 2, (p.stdout, p.stderr))
        self.assertFalse(p.stdout.strip())
        self.assertIn("Shared.t", p.stderr)
        self.assertRegex(p.stderr.lower(), r"duplicate|ambiguous|ownership|owner|multiple")

if __name__ == "__main__":
    unittest.main()
