"""Extra native strict-module visibility, declaration-kind and empty-scope regression."""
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
class NativeKindsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean = Path(LEAN_ENV)
        if not cls.lean.is_absolute() or not cls.lean.is_file() or not os.access(cls.lean, os.X_OK):
            raise AssertionError("LEANPROOFAUDIT_TEST_LEAN must be an existing absolute executable")
        cls.temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-kinds-")
        cls.addClassCleanup(cls.temp.cleanup)
        cls.root = Path(cls.temp.name)
        env = os.environ.copy()
        for key in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH"):
            env.pop(key, None)
        env["LEAN_NUM_THREADS"] = "1"
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["PATH"] = str(cls.lean.parent) + os.pathsep + env.get("PATH", "")
        for variant, module in (("kinds", "AuditKinds"), ("empty", "AuditEmpty")):
            src = PROJECT / "tests/fixtures" / variant / (module + ".lean")
            shutil.copyfile(src, cls.root / src.name)
            p = subprocess.run([str(cls.lean), "-DwarningAsError=true", "-o", module + ".olean",
                                module + ".lean"], cwd=cls.root, env=env, capture_output=True,
                               text=True, timeout=45)
            if p.returncode:
                raise AssertionError((module, p.stderr, p.stdout))
            if not (cls.root / (module + ".olean")).is_file():
                raise AssertionError(f"missing built module: {module}")
        # A named module needs an actual private artifact to audit hidden declarations.
        private = cls.root / "AuditKinds.olean.private"
        if not private.is_file() or private.stat().st_size == 0:
            raise AssertionError("named module private facet missing")

    def export(self, module, code):
        p = run_cli("snapshot", "--lean", self.lean,
                    "--module", module, "--cwd", self.root, "--lean-path", self.root)
        self.assertEqual(p.returncode, code, (p.stdout, p.stderr))
        return json.loads(p.stdout)

    def test_actual_named_module_kinds_and_visibility(self):
        data = self.export("AuditKinds", 0)
        ds = {d["name"]: d for d in data["declarations"]}
        self.assertEqual(data["modules"], ["AuditKinds"])
        self.assertEqual(data["metadata"]["module_declaration_counts"], {"AuditKinds": len(ds)})
        self.assertTrue(all(d["module"] == "AuditKinds" and isinstance(d["axioms"], list)
                            for d in ds.values()))
        self.assertEqual(ds["AuditKinds.storedValue"]["kind"], "opaque")
        self.assertIsNotNone(ds["AuditKinds.storedValue"]["value_repr"])
        self.assertEqual(ds["AuditKinds.Token"]["kind"], "inductive")
        self.assertEqual(ds["AuditKinds.Token.a"]["kind"], "constructor")
        self.assertEqual(ds["AuditKinds.Token.rec"]["kind"], "recursor")
        hidden = [d for n, d in ds.items() if n.endswith(".AuditKinds.hidden")]
        self.assertEqual(len(hidden), 1, [n for n in ds if "hidden" in n])
        self.assertEqual(hidden[0]["visibility"], "private")
        self.assertEqual(hidden[0]["kind"], "theorem")
        generated = [d for n, d in ds.items() if "AuditKinds.select." in n
                     and (".match_" in n or ".eq_" in n)]
        self.assertTrue(generated, sorted(ds))
        self.assertTrue(all(d["visibility"] == "private" for d in generated), generated)
        # In module mode only exposed definition bodies export their matcher
        # auxiliaries; unexposed select above has a private matcher. This pair
        # independently tests private precedence and a real internal-detail name.
        exposed = [d for n, d in ds.items() if n.startswith("AuditKinds.exposedSelect.")
                   and (".match_" in n or ".eq_" in n)]
        self.assertTrue(exposed, sorted(ds))
        self.assertTrue(any(d["visibility"] == "internal" for d in exposed), exposed)
        self.assertEqual(ds["AuditKinds.select"]["visibility"], "public")
        self.assertEqual(ds["AuditKinds.exposedSelect"]["visibility"], "public")
        self.assertEqual(ds["AuditKinds.storedValue"]["visibility"], "public")
        self.assertNotIn("Nat.add", ds)
        self.assertNotIn("True", ds)

    def test_actual_empty_imports_only_module_is_indeterminate(self):
        data = self.export("AuditEmpty", 2)
        self.assertEqual(data["modules"], ["AuditEmpty"])
        self.assertEqual(data["declarations"], [])
        self.assertEqual(data["metadata"]["module_declaration_counts"], {"AuditEmpty": 0})


if __name__ == "__main__":
    unittest.main()
