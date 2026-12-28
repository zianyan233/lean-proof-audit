"""Changed-file matching must not invent a path by collapsing a parent segment."""

import json
from pathlib import Path
import unittest

from leanproofaudit.graph import plan
from test_compare import run_cli


ROOT = Path(__file__).resolve().parent / "fixtures" / "base"
MODULE = "AuditFixture"
FILENAME = MODULE + ".lean"


class ChangedPathAliasTests(unittest.TestCase):
    def assert_rejected(self, result, path):
        self.assertEqual(result["status"], "incomplete")
        self.assertEqual(result["result"], "indeterminate")
        self.assertFalse(result["complete"])
        self.assertEqual(result["changed"], [])
        self.assertEqual(result["affected"], [])
        self.assertTrue(any(issue["code"] == "invalid_changed_path" and
                            issue["path"] == str(path) for issue in result["issues"]))

    def test_no_parent_alias_for_relative_or_absolute_path(self):
        # One prefix does not exist; the other is a real on-disk directory.
        # Lexically both would collapse to the same known file.
        self.assertTrue((ROOT / FILENAME).is_file())
        self.assertFalse((ROOT / "no-such-directory").exists())
        forms = [f"no-such-directory/../{FILENAME}",
                 f"../{ROOT.name}/{FILENAME}",
                 str(ROOT / "no-such-directory" / ".." / FILENAME),
                 ROOT / ".." / ROOT.name / FILENAME]
        for form in forms:
            with self.subTest(form=form):
                result = plan(ROOT, [form])
                self.assert_rejected(result, form)

    def test_cli_rejects_alias_and_preserves_partial_known_cone(self):
        bad = f"no-such-directory/../{FILENAME}"
        rejected = run_cli("plan", "--source-root", ROOT, "--changed", bad)
        self.assertEqual(rejected.returncode, 2, (rejected.stdout, rejected.stderr))
        self.assert_rejected(json.loads(rejected.stdout), bad)

        mixed = run_cli("plan", "--source-root", ROOT,
                        "--changed", MODULE, "--changed", bad)
        self.assertEqual(mixed.returncode, 2, (mixed.stdout, mixed.stderr))
        result = json.loads(mixed.stdout)
        self.assertFalse(result["complete"])
        self.assertEqual(result["changed"], [MODULE])
        self.assertEqual(result["affected"], [MODULE])
        self.assertTrue(any(issue["code"] == "invalid_changed_path" for issue in result["issues"]))

    def test_ordinary_paths_and_module_names_still_match(self):
        expected = plan(ROOT, [MODULE])
        self.assertTrue(expected["complete"], expected["issues"])
        for form in [FILENAME, "./" + FILENAME, ROOT / FILENAME]:
            with self.subTest(form=form):
                self.assertEqual(plan(ROOT, [form]), expected)
        self.assertEqual(expected["affected"], [MODULE])
        self.assertEqual(expected["scope"]["runtime_dependencies"], "not-inspected")
        self.assertEqual(expected["scope"]["implicit_init"], "not-included")


if __name__ == "__main__":
    unittest.main()
