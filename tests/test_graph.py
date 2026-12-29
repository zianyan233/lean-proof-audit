"""Explicit source-only import planning: no claim to actual Lean loaded-module closure."""
import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from test_compare import run_cli
from leanproofaudit.graph import _same_cross_metadata, _same_windows_entry_metadata


class GraphPlanningTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-graph-")
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.root = self.base / "src"
        self.root.mkdir()

    def test_windows_scandir_without_file_identity_matches_lstat(self):
        # Windows DirEntry.stat() can expose zero st_dev/st_ino while fstat()
        # and lstat() return a usable identity for the same unchanged file.
        shared = dict(st_mode=0o100644, st_size=12, st_mtime_ns=123,
                      st_ctime_ns=456)
        scanned = SimpleNamespace(**shared, st_dev=0, st_ino=0)
        opened = SimpleNamespace(**shared, st_dev=7, st_ino=99)
        replaced = SimpleNamespace(**shared, st_dev=7, st_ino=100)
        self.assertTrue(_same_windows_entry_metadata(scanned, opened))
        self.assertTrue(_same_cross_metadata(opened, opened, windows=True))
        self.assertFalse(_same_cross_metadata(opened, replaced, windows=True))
        # Missing identity belongs only to the initial Windows DirEntry.
        self.assertFalse(_same_cross_metadata(opened, scanned, windows=True))

    def put(self, relative, content, root=None):
        p = (root or self.root) / relative
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
        return p

    def plan(self, *changed, roots=None, code=0, rebuild_batches=False):
        args = ["plan"]
        if rebuild_batches:
            args.append("--rebuild-batches")
        for root in roots or [self.root]:
            args += ["--source-root", root]
        for c in changed:
            args += ["--changed", c]
        p = run_cli(*args)
        self.assertEqual(p.returncode, code, (p.stdout, p.stderr))
        out = json.loads(p.stdout)
        self.assertEqual(out["schema"], "leanproofaudit.plan/v1")
        self.assertEqual(out["result"], "pass" if code == 0 else "indeterminate")
        self.assertIsInstance(out["complete"], bool)
        if code == 2:
            self.assertFalse(out["complete"])
        return out

    def test_reverse_closure_cycle_free_comment_and_string_false_import(self):
        a = self.put("A.lean", "prelude\n/- import Ghost /- nested import Worse -/ -/\n"
                               'def note : String := "import NotADependency"\n')
        self.put("B.lean", "-- import Ghost\nprelude\nimport A\ndef b := 1\n")
        self.put("C.lean", "prelude\nimport B\n")
        self.put("D.lean", "prelude\n")
        one = self.plan("A")
        self.assertEqual(one["affected"], ["A", "B", "C"])
        self.assertEqual(one["changed"], ["A"])
        self.assertEqual(self.plan(a)["affected"], one["affected"])
        self.assertEqual(self.plan("A.lean")["affected"], one["affected"])
        self.assertEqual(self.plan("A"), one)
        mods = {m["name"]: m for m in one["modules"]}
        self.assertEqual(set(mods), {"A", "B", "C", "D"})
        self.assertEqual(mods["A"]["imports"], [])
        self.assertNotIn("Ghost", str(one["unresolved_external"]))

    def test_rebuild_batches_are_incremental_deterministic_and_opt_in(self):
        self.put("ZBase.lean", "prelude\n")
        self.put("Unchanged.lean", "prelude\n")
        self.put("BRight.lean", "prelude\nimport ZBase\n")
        self.put("CLeft.lean", "prelude\nimport ZBase\nimport Unchanged\n")
        self.put("AApp.lean", "prelude\nimport CLeft\nimport BRight\nimport BRight\n")
        self.put("DSeparate.lean", "prelude\n")
        default = self.plan("ZBase", "DSeparate", "BRight")
        opted = self.plan("BRight", "DSeparate", "ZBase", rebuild_batches=True)
        self.assertEqual(opted.pop("rebuild_batches"),
                         [["DSeparate", "ZBase"], ["BRight", "CLeft"], ["AApp"]])
        self.assertNotIn("rebuild_batches", default)
        self.assertEqual(opted, default)
        self.assertEqual(self.plan("AApp", rebuild_batches=True)["rebuild_batches"], [["AApp"]])

    def test_incomplete_scan_never_yields_partial_rebuild_batches(self):
        self.put("Known.lean", "prelude\n")
        self.plan("Known", rebuild_batches=True)
        self.assertIsNone(self.plan("Unknown", code=2, rebuild_batches=True)["rebuild_batches"])
        other = self.put("Other.lean", "prelude\nimport MissingExternal\n")
        unresolved = self.plan("Known", code=2, rebuild_batches=True)
        self.assertEqual(unresolved["affected"], ["Known"])
        self.assertIsNone(unresolved["rebuild_batches"])
        other.write_text("prelude\nimport Other\n", encoding="utf-8")
        cycle = self.plan("Known", code=2, rebuild_batches=True)
        self.assertEqual(cycle["affected"], ["Known"])
        self.assertIsNone(cycle["rebuild_batches"])

    def test_module_header_public_and_meta_imports(self):
        self.put("A.lean", "prelude\n")
        self.put("B.lean", "prelude\n")
        self.put("Foo/Bar.lean", "module\nprelude\npublic import A\nmeta import B\n")
        out = self.plan("A", "B")
        self.assertEqual(out["affected"], ["A", "B", "Foo.Bar"])
        self.assertEqual(out["changed"], ["A", "B"])

    def test_multiline_combined_import_modifiers(self):
        self.put("A.lean", "prelude\n")
        self.put("B.lean", "module\nprelude\npublic\nmeta\nimport\nA\n")
        self.put("C.lean", "module\nprelude\nmeta\nimport all\nA\n")
        out = self.plan("A")
        self.assertEqual(out["affected"], ["A", "B", "C"])
        # Lean.Parser.Module.lean rejects the public + all combination.
        self.put("B.lean", "module\nprelude\npublic\nmeta\nimport all\nA\n")
        self.plan("A", code=2)

    def test_escaped_dot_component_distinct_from_nested_module(self):
        self.put("A.B.lean", "prelude\n")
        self.put("A/B.lean", "prelude\n")
        self.put("Consumer.lean", "prelude\nimport «A.B»\n")
        out = self.plan("«A.B»")
        self.assertEqual(set(out["affected"]), {"«A.B»", "Consumer"})
        nested = self.plan("A.B")
        self.assertEqual(nested["affected"], ["A.B"])

    def test_late_import_after_documentation_is_indeterminate(self):
        self.put("A.lean", "prelude\n")
        self.put("B.lean", "/-! Module documentation. -/\nimport A\n")
        self.plan("A", code=2)

    def test_import_cycle_indeterminate(self):
        self.put("A.lean", "prelude\nimport B\n")
        self.put("B.lean", "prelude\nimport A\n")
        out = self.plan("A", code=2)
        self.assertTrue(out["issues"])

    def test_malformed_or_unterminated_header_not_green(self):
        self.put("A.lean", "prelude\n/- unclosed\nimport B\n")
        self.plan("A", code=2)

    def test_duplicate_module_across_roots_not_green(self):
        other = self.base / "other"
        other.mkdir()
        self.put("A.lean", "prelude\n")
        self.put("A.lean", "prelude\n", root=other)
        self.plan("A", roots=[self.root, other], code=2)

    def test_unknown_or_outside_changed_path_indeterminate(self):
        self.put("A.lean", "prelude\n")
        outside = self.base / "outside.lean"
        outside.write_text("prelude\n", encoding="utf-8")
        self.plan("Missing", code=2)
        self.plan(outside, code=2)

    def test_symlink_cannot_traverse_outside_declared_roots(self):
        self.put("A.lean", "prelude\n")
        outside = self.base / "outside.lean"
        outside.write_text("import SecretOutsideRoot\n", encoding="utf-8")
        try:
            (self.root / "Leaked.lean").symlink_to(outside)
        except OSError as exc:
            # Windows without developer mode or the symlink privilege cannot
            # create this fixture. Other errors are test failures, not skips.
            if os.name == "nt" and getattr(exc, "winerror", None) == 1314:
                self.skipTest(f"Windows symlink privilege unavailable: {exc}")
            raise
        out = self.plan("A", code=2)
        self.assertNotIn("SecretOutsideRoot", json.dumps(out))

    def test_native_two_file_plan_and_unresolved_import(self):
        # Real filesystem + CLI smoke, also required on Windows. No symlink
        # privilege, subprocess shim, or Lean compiler is needed for planning.
        a = self.put("A.lean", "prelude\n")
        self.put("B.lean", "prelude\nimport A\n")
        by_name = self.plan("A")
        by_path = self.plan(a.resolve(strict=True))
        self.assertTrue(by_name["complete"])
        self.assertEqual(by_name["affected"], ["A", "B"])
        self.assertEqual(by_path["changed"], ["A"])
        self.assertEqual(by_path["affected"], ["A", "B"])
        self.put("B.lean", "prelude\nimport A\nimport Missing\n")
        incomplete = self.plan("A", code=2)
        self.assertEqual(incomplete["unresolved_external"],
                         [{"module": "Missing", "importers": ["B"]}])

    def test_unknown_import_and_implicit_init_are_not_runtime_provenance(self):
        self.put("A.lean", "import Outside.Module\n")
        # This is an explicit-local graph. Its result MUST expose unresolved external
        # dependencies and non-observed runtime imports, never certify actual closure.
        p = run_cli("plan", "--source-root", self.root, "--changed", "A")
        self.assertEqual(p.returncode, 2, (p.stdout, p.stderr))
        out = json.loads(p.stdout)
        self.assertFalse(out["complete"])
        self.assertEqual(out["unresolved_external"], [{"module": "Outside.Module", "importers": ["A"]}])
        self.assertNotIn("runtime_verified", out)
        self.assertIn('"runtime_dependencies": "not-inspected"', json.dumps(out))
        self.assertIn('"implicit_init": "not-included"', json.dumps(out))

    def test_explicit_local_success_never_injects_implicit_init(self):
        self.put("A.lean", "def a := 1\n")
        self.put("B.lean", "import A\n")
        out = self.plan("A")
        self.assertEqual(out["affected"], ["A", "B"])
        self.assertIn('"runtime_dependencies": "not-inspected"', json.dumps(out))
        self.assertIn('"implicit_init": "not-included"', json.dumps(out))
        self.assertEqual(out["unresolved_external"], [])

    def test_unsupported_private_import_is_not_silently_validated(self):
        self.put("A.lean", "prelude\n")
        self.put("B.lean", "module\nprelude\nprivate import A\n")
        self.plan("A", code=2)


if __name__ == "__main__":
    unittest.main()
