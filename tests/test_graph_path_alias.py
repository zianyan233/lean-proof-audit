"""Changed-file matching must not invent a path by collapsing a parent segment."""

import json
import os
from pathlib import Path, PureWindowsPath
import stat
import tempfile
from types import SimpleNamespace
from unittest import mock
import unittest

from leanproofaudit.graph import plan, _ordinary_windows_alias_root, _selected_root_alias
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

    def test_selected_windows_root_alias_uses_only_exact_lexical_prefix(self):
        # Deterministic model of the 8.3 ancestor alias observed on both native
        # Windows runners. PureWindowsPath has no filesystem resolver.
        raw = PureWindowsPath(r"C:\Users\RUNNER~1\AppData\Local\Temp\fixture\src")
        canonical = PureWindowsPath(r"C:\Users\runneradmin\AppData\Local\Temp\fixture\src")
        scanned = {str(canonical / "A.lean"), str(canonical / "LongDirectory" / "B.lean")}
        match = _selected_root_alias(raw / "A.lean", raw, canonical)
        self.assertIsNotNone(match)
        self.assertEqual(str(match), str(canonical / "A.lean"))
        self.assertIn(str(match), scanned)
        nested = _selected_root_alias(raw / "LongDirectory" / "B.lean", raw, canonical)
        self.assertEqual(str(nested), str(canonical / "LongDirectory" / "B.lean"))

        # Unselected aliases, sibling prefixes, root-case changes, parent
        # segments, drive-relative paths, and empty suffixes are not remapped.
        for path in (canonical / "A.lean", raw.parent / "src-other" / "A.lean",
                     PureWindowsPath(str(raw).replace("RUNNER~1", "RUNNER~2")) / "A.lean",
                     PureWindowsPath(str(raw).replace("RUNNER~1", "runner~1")) / "A.lean",
                     raw / ".." / "src" / "A.lean", PureWindowsPath(r"C:A.lean"), raw):
            with self.subTest(path=path):
                self.assertIsNone(_selected_root_alias(path, raw, canonical))
        # Preserve the entire descendant suffix literally. Neither another
        # 8.3 component nor a case variant may invent a scanned path.
        for suffix in (PureWindowsPath("LONGDI~1", "B.lean"), PureWindowsPath("a.lean")):
            with self.subTest(suffix=suffix):
                mapped = _selected_root_alias(raw / suffix, raw, canonical)
                self.assertIsNotNone(mapped)
                self.assertEqual(mapped.parts, canonical.parts + suffix.parts)
                self.assertNotIn(str(mapped), scanned)

    def test_windows_alias_guard_requires_ordinary_ancestors_and_same_root_identity(self):
        raw = PureWindowsPath(r"C:\Users\RUNNER~1\Temp\fixture\src")
        canonical = PureWindowsPath(r"C:\Users\runneradmin\Temp\fixture\src")
        ancestors = [*reversed(raw.parents), raw]
        suspicious = str(raw.parents[2])
        ordinary = dict(st_mode=stat.S_IFDIR | 0o755, st_ino=99, st_dev=7,
                        st_file_attributes=0)
        calls = []

        class ModeledPath:
            def __init__(self, path, replacements):
                self.path = path
                self.replacements = replacements

            @property
            def parts(self):
                return self.path.parts

            @property
            def parents(self):
                return tuple(ModeledPath(p, self.replacements) for p in self.path.parents)

            def is_absolute(self):
                return self.path.is_absolute()

            def lstat(self):
                key = str(self.path)
                calls.append(key)
                value = self.replacements.get(key, ordinary)
                if isinstance(value, OSError):
                    raise value
                return SimpleNamespace(**value)

        def guard(replacements):
            calls.clear()
            return _ordinary_windows_alias_root(ModeledPath(raw, replacements),
                                                ModeledPath(canonical, replacements))

        self.assertTrue(guard({}))
        self.assertEqual(calls, [str(a) for a in ancestors] + [str(canonical)])
        # Never inspect a descendant beyond an observed reparse point,
        # symlink, non-directory, or unavailable selected-root ancestor.
        for observed in (dict(ordinary, st_file_attributes=stat.FILE_ATTRIBUTE_REPARSE_POINT),
                         dict(ordinary, st_mode=stat.S_IFLNK | 0o777),
                         dict(ordinary, st_mode=stat.S_IFREG | 0o644),
                         OSError("unavailable selected root ancestor")):
            with self.subTest(observed=observed):
                self.assertFalse(guard({suspicious: observed}))
                self.assertEqual(calls[-1], suspicious)
                self.assertNotIn(str(raw), calls)
                self.assertNotIn(str(canonical), calls)
        for path, bad in ((raw, dict(ordinary, st_ino=0)),
                          (canonical, dict(ordinary, st_ino=0)),
                          (canonical, dict(ordinary, st_ino=100)),
                          (canonical, dict(ordinary, st_dev=8)),
                          (canonical, dict(ordinary, st_file_attributes=stat.FILE_ATTRIBUTE_REPARSE_POINT))):
            with self.subTest(path=path, bad=bad):
                self.assertFalse(guard({str(path): bad}))

    def test_actual_selected_temp_root_accepts_canonical_and_windows_raw_absolute(self):
        # On affected Windows runners tempfile's ancestor is a real short
        # path. Keep its original spelling rather than canonicalizing input.
        with tempfile.TemporaryDirectory(prefix="leanproofaudit-root-alias-") as td:
            raw = Path(td).absolute() / "src"
            raw.mkdir()
            a = raw / "A.lean"
            a.write_bytes(b"prelude\n")
            (raw / "B.lean").write_bytes(b"prelude\nimport A\n")
            direct = a.resolve(strict=True)
            expected = plan(raw, "A")
            self.assertTrue(expected["complete"], expected["issues"])
            self.assertEqual(expected["affected"], ["A", "B"])
            self.assertEqual(plan(raw, direct), expected)
            if os.name == "nt" or str(a) == str(direct):
                # The Windows raw root alias is explicitly selected; both
                # canonical and raw changed spellings must produce one plan.
                self.assertEqual(plan(raw, a), expected)
                p = run_cli("plan", "--source-root", raw, "--changed", a)
                self.assertEqual(p.returncode, 0, (p.stdout, p.stderr))
                self.assertEqual(json.loads(p.stdout), expected)
            else:
                # The narrowly scoped fix must not widen pre-existing POSIX
                # handling of lexical aliases to canonical root ancestors.
                bad = plan(raw, a)
                self.assertFalse(bad["complete"])
                self.assertTrue(any(x["code"] == "unknown_changed_path" for x in bad["issues"]))

    def test_unscanned_changed_descendant_is_not_resolved_or_statted(self):
        unknown = ROOT / "unselected-descendant-alias" / FILENAME
        saved_resolve, saved_stat, saved_lstat = Path.resolve, Path.stat, Path.lstat

        def guard(method):
            def guarded(path, *args, **kwargs):
                if path == unknown:
                    raise AssertionError("an unscanned changed descendant was inspected")
                return method(path, *args, **kwargs)
            return guarded

        with mock.patch.object(Path, "resolve", guard(saved_resolve)), \
                mock.patch.object(Path, "stat", guard(saved_stat)), \
                mock.patch.object(Path, "lstat", guard(saved_lstat)):
            out = plan(ROOT, unknown)
        self.assertEqual(out["result"], "indeterminate")
        self.assertFalse(out["complete"])
        self.assertEqual(out["changed"], [])
        self.assertTrue(any(i["code"] == "unknown_changed_path" and i["path"] == str(unknown)
                            for i in out["issues"]))

    def test_overlapping_roots_remain_ambiguous_for_absolute_changed_path(self):
        # One scanned file is A under the inner root and Nested.A under the
        # outer root. Root alias mapping may not discard either match.
        with tempfile.TemporaryDirectory(prefix="leanproofaudit-root-overlap-") as td:
            raw = Path(td).absolute() / "src"
            raw.mkdir()
            inner = raw / "Nested"
            inner.mkdir()
            a = inner / "A.lean"
            a.write_bytes(b"prelude\n")
            paths = [a.resolve(strict=True)]
            if os.name == "nt":
                paths.append(a)
            for path in paths:
                with self.subTest(path=path):
                    out = plan([raw, inner], path)
                    self.assertFalse(out["complete"], out)
                    self.assertEqual(out["result"], "indeterminate")
                    self.assertEqual(out["changed"], ["A", "Nested.A"])
                    self.assertTrue(any(x["code"] == "ambiguous_source_path" for x in out["issues"]))
                    self.assertTrue(any(x["code"] == "ambiguous_changed_path" for x in out["issues"]))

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
