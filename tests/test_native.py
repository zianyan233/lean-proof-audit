"""Opt-in actual tiny Lean fixture compilation/export/compare (no Mathlib, no network).

Run with LEANPROOFAUDIT_TEST_LEAN=/absolute/path/to/lean and PYTHONPATH=src.
Without the explicit path this class is skipped in the portable synthetic suite.
CI must set the path and treat missing or invalid compiler as a test failure.
"""
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from test_compare import PROJECT, run_cli

LEAN_ENV = os.environ.get("LEANPROOFAUDIT_TEST_LEAN")

@unittest.skipUnless(LEAN_ENV, "actual Lean test requires LEANPROOFAUDIT_TEST_LEAN")
class NativeFixtureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean = Path(LEAN_ENV)
        if not cls.lean.is_absolute() or not cls.lean.is_file() or not os.access(cls.lean, os.X_OK):
            raise AssertionError("LEANPROOFAUDIT_TEST_LEAN must be an existing absolute executable")
        cls.temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-native-")
        cls.addClassCleanup(cls.temp.cleanup)
        cls.root = Path(cls.temp.name)
        cls.snapshots = {}
        cls.env = os.environ.copy()
        cls.env["LEAN_PATH"] = ""
        cls.env["LEAN_NUM_THREADS"] = "1"
        cls.env["PYTHONDONTWRITEBYTECODE"] = "1"
        cls.env["PATH"] = str(cls.lean.parent) + os.pathsep + cls.env.get("PATH", "")
        cls.version = subprocess.run([str(cls.lean), "--version"], env=cls.env, capture_output=True,
                                     text=True, timeout=20, check=True).stdout
        for fixture in sorted((PROJECT / "tests" / "fixtures").glob("*/AuditFixture.lean")):
            out = cls.root / fixture.parent.name
            out.mkdir()
            shutil.copyfile(fixture, out / "AuditFixture.lean")
            build = subprocess.run([str(cls.lean), "-o", "AuditFixture.olean", "AuditFixture.lean"],
                                   cwd=out, env=cls.env, capture_output=True, text=True, timeout=45)
            if build.returncode:
                raise AssertionError((fixture.name, fixture.parent.name, build.stdout, build.stderr))
            dest = out / "snapshot.json"
            emit = run_cli("snapshot", "--lean", cls.lean,
                           "--module", "AuditFixture", "--cwd", out, "--lean-path", out, "-o", dest)
            if emit.returncode:
                raise AssertionError((fixture.parent.name, emit.stdout, emit.stderr))
            cls.snapshots[fixture.parent.name] = dest
        sizes = sum(p.stat().st_size for p in cls.root.rglob("*") if p.is_file())
        if sizes >= 20 * 1024 * 1024:
            raise AssertionError(f"tiny fixture output exceeds 20 MiB: {sizes}")

    def read(self, name):
        return json.loads(self.snapshots[name].read_text(encoding="utf-8"))

    def compare(self, name, code, *opts):
        p = run_cli("compare", self.snapshots["base"], self.snapshots[name], *opts)
        self.assertEqual(p.returncode, code, (p.stdout, p.stderr))
        return json.loads(p.stdout)

    def test_actual_snapshot_target_scope_and_true_version(self):
        data = self.read("base")
        self.assertEqual(data["modules"], ["AuditFixture"])
        match = re.fullmatch(r"Lean \(version ([^,\r\n]+), [^,\r\n]+, commit ([0-9a-f]{7,64}), [^)\r\n]+\)",
                             self.version.strip())
        self.assertIsNotNone(match, self.version)
        self.assertEqual(data["lean_version"], f"{match[1]}+{match[2]}")
        self.assertEqual(data["metadata"]["module_declaration_counts"],
                         {"AuditFixture": len(data["declarations"])})
        names = {d["name"] for d in data["declarations"]}
        self.assertIn("AuditFixture.stable", names)
        self.assertIn("AuditFixture.inc", names)
        self.assertNotIn("Nat.add", names)
        self.assertTrue(all(d["module"] == "AuditFixture" for d in data["declarations"]))

    def test_real_same_api_valid_proof_body_change(self):
        self.compare("proof_only", 0, "--strict-private")
        before = (PROJECT / "tests" / "fixtures" / "base" / "AuditFixture.lean").read_bytes()
        after = (PROJECT / "tests" / "fixtures" / "proof_only" / "AuditFixture.lean").read_bytes()
        self.assertNotEqual(before, after)

    def test_real_type_or_binder_change(self):
        self.compare("type_changed", 1)
        self.compare("binder_changed", 1)

    def test_real_missing_public_and_strict_private(self):
        self.compare("public_removed", 1)
        self.compare("private_removed", 1, "--strict-private")

    def test_real_changed_definition_value(self):
        self.compare("value_changed", 1)

    def test_real_reachable_custom_axiom_and_sorry(self):
        self.compare("custom_axiom", 1)
        self.compare("sorry_added", 1)
        for name, suspect in (("custom_axiom", "AuditFixture.bad"), ("sorry_added", "sorryAx")):
            ds = {d["name"]: d for d in self.read(name)["declarations"]}
            self.assertIn(suspect, ds["AuditFixture.trustBoundary"]["axioms"])

    def test_real_preexisting_custom_axiom_is_advisory_not_cleanliness(self):
        path = self.snapshots["custom_axiom"]
        p = run_cli("compare", path, path)
        self.assertEqual(p.returncode, 0, (p.stdout, p.stderr))
        result = json.loads(p.stdout)
        self.assertTrue(any(c["category"] == "preexisting_disallowed_axioms" and
                            c["severity"] == "info" for c in result["changes"]))
        strict = run_cli("compare", path, path, "--strict-axioms")
        self.assertEqual(strict.returncode, 1, (strict.stdout, strict.stderr))
        self.assertEqual(json.loads(strict.stdout)["result"], "fail")

    def test_real_preexisting_sorry_is_advisory_but_strict_never_allows_it(self):
        path = self.snapshots["sorry_added"]
        advisory = run_cli("compare", path, path)
        self.assertEqual(advisory.returncode, 0, (advisory.stdout, advisory.stderr))
        self.assertTrue(any(c["category"] == "preexisting_disallowed_axioms" and
                            c["severity"] == "info" for c in json.loads(advisory.stdout)["changes"]))
        for options in (("--strict-axioms",), ("--strict-axioms", "--allow-axiom", "sorryAx")):
            strict = run_cli("compare", path, path, *options)
            self.assertEqual(strict.returncode, 1, (strict.stdout, strict.stderr))
            self.assertEqual(json.loads(strict.stdout)["result"], "fail")
        self.compare("sorry_added", 1, "--allow-axiom", "sorryAx")

    def test_real_missing_built_module_is_not_an_empty_pass(self):
        root = self.snapshots["base"].parent
        p = run_cli("snapshot", "--lean", self.lean,
                    "--module", "DefinitelyMissingAuditFixture", "--cwd", root,
                    "--lean-path", root)
        self.assertEqual(p.returncode, 2, (p.stdout, p.stderr))

    def test_real_deterministic_repeat_export(self):
        before = self.snapshots["base"].read_bytes()
        root = self.snapshots["base"].parent
        repeat = root / "repeat.json"
        emit = run_cli("snapshot", "--lean", self.lean, "--exporter", PROJECT / "src/leanproofaudit/Export.lean",
                       "--module", "AuditFixture", "--cwd", root, "--lean-path", root, "-o", repeat)
        self.assertEqual(emit.returncode, 0, (emit.stdout, emit.stderr))
        self.assertEqual(before, repeat.read_bytes())


if __name__ == "__main__":
    unittest.main()
