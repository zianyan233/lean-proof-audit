"""Race-detection regressions for real POSIX files and modeled Windows stat APIs.

The Windows metadata tests are deterministic simulations, not evidence of an
actual Windows execution. The real two-file CLI smoke in test_graph.py runs on
every supported test platform, including the separately configured Windows job.
"""
import os
from pathlib import Path
import stat
import tempfile
import time
from types import SimpleNamespace
from unittest import mock
import unittest

from leanproofaudit import graph


STAT_FIELDS = ("st_dev", "st_ino", "st_mode", "st_size", "st_mtime_ns", "st_ctime_ns")


def record(st, **changes):
    values = {key: getattr(st, key) for key in STAT_FIELDS}
    for key in ("st_birthtime_ns", "st_file_attributes", "st_reparse_tag"):
        if hasattr(st, key):
            values[key] = getattr(st, key)
    values.update(changes)
    return SimpleNamespace(**values)


@unittest.skipUnless(os.name == "posix", "actual POSIX metadata-change clock semantics required")
class PosixFileIdentityTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-metadata-")
        self.addCleanup(self.temp.cleanup)
        self.top = Path(self.temp.name).resolve()
        self.root = self.top / "source"
        self.root.mkdir()
        self.a = self.root / "A.lean"
        self.a.write_bytes(b"prelude\nimport B\n")
        self.initial = self.a.lstat()

    def overwrite_restore_mtime(self):
        # Same length, mode, inode and mtime; the actual POSIX ctime must be
        # observed changing. A bounded retry handles coarse filesystem clocks.
        changed = b"prelude\nimport C\n"
        self.assertEqual(len(changed), self.initial.st_size)
        deadline = time.monotonic() + 2.5
        while True:
            self.a.write_bytes(changed)
            os.utime(self.a, ns=(self.initial.st_atime_ns, self.initial.st_mtime_ns))
            after = os.stat(self.a, follow_symlinks=False)
            if after.st_ctime_ns != self.initial.st_ctime_ns:
                break
            self.assertLess(time.monotonic(), deadline, "filesystem did not expose a changed ctime")
            time.sleep(0.02)
        for key in STAT_FIELDS[:-1]:
            self.assertEqual(getattr(after, key), getattr(self.initial, key), key)
        self.assertNotEqual(after.st_ctime_ns, self.initial.st_ctime_ns)
        self.assertEqual(self.a.read_bytes(), changed)

    def test_same_size_mtime_restored_before_open_is_rejected(self):
        self.overwrite_restore_mtime()
        with self.assertRaisesRegex(OSError, "source changed before header scan"):
            graph._read_header(self.a, self.initial)

    def test_same_size_mtime_restored_after_read_before_final_path_stat_is_rejected(self):
        saved = Path.lstat
        changed = False

        def mutate_on_final_stat(path, *args, **kwargs):
            nonlocal changed
            if path == self.a and not changed:
                changed = True
                self.overwrite_restore_mtime()
            return saved(path, *args, **kwargs)

        with mock.patch.object(Path, "lstat", mutate_on_final_stat):
            with self.assertRaisesRegex(OSError, "source changed during header scan"):
                graph._read_header(self.a, self.initial)
        self.assertTrue(changed)
        self.assertEqual(self.a.read_bytes(), b"prelude\nimport C\n")

    def test_scanned_path_atomically_replaced_before_open_is_indeterminate(self):
        # Same bytes and restored mtime but definitely a different inode. The
        # injection happens just after scanner resolve, after its DirEntry.stat.
        self.a.write_bytes(b"prelude\n")
        initial = self.a.lstat()
        replacement = self.top / "replacement.lean"
        replacement.write_bytes(b"prelude\n")
        os.utime(replacement, ns=(initial.st_atime_ns, initial.st_mtime_ns))
        original_replacement = replacement.lstat()
        self.assertNotEqual((original_replacement.st_dev, original_replacement.st_ino),
                            (initial.st_dev, initial.st_ino))
        original_resolve = Path.resolve
        replaced = False

        def replace_after_resolution(path, *args, **kwargs):
            nonlocal replaced
            result = original_resolve(path, *args, **kwargs)
            if path == self.a and not replaced:
                replaced = True
                os.replace(replacement, self.a)
            return result

        with mock.patch.object(Path, "resolve", replace_after_resolution):
            answer = graph.plan([self.root], ["A"])
        self.assertTrue(replaced)
        self.assertEqual(self.a.read_bytes(), b"prelude\n")
        self.assertEqual(self.a.lstat().st_ino, original_replacement.st_ino)
        self.assertFalse(answer["complete"], answer)
        self.assertEqual(answer["result"], "indeterminate")
        self.assertTrue(any(i["code"] == "source_unreadable" for i in answer["issues"]), answer)

    def test_partial_zero_device_cannot_hide_different_inode_on_posix(self):
        real_fstat = os.fstat

        def wrong_identity(fd):
            st = real_fstat(fd)
            return record(st, st_dev=0, st_ino=st.st_ino + 1)

        with mock.patch.object(os, "fstat", wrong_identity):
            with self.assertRaisesRegex(OSError, "source changed before header scan"):
                graph._read_header(self.a, self.initial)
        # A fabricated missing DirEntry-style identity is not portable to POSIX.
        with self.assertRaisesRegex(OSError, "source changed before header scan"):
            graph._read_header(self.a, record(self.initial, st_dev=0, st_ino=0))

    def test_unchanged_file_can_still_be_read(self):
        header = graph._read_header(self.a, self.initial)
        self.assertEqual([x["module"] for x in header.imports], ["B"])
        self.assertEqual(header.issues, [])


class WindowsMetadataModelTests(unittest.TestCase):
    def win(self, *, modern=True, **changes):
        fields = dict(st_dev=7, st_ino=99, st_mode=stat.S_IFREG | 0o644,
                      st_size=12, st_mtime_ns=123, st_ctime_ns=456,
                      st_file_attributes=0, st_reparse_tag=0)
        if modern:
            fields["st_birthtime_ns"] = 456
        fields.update(changes)
        return SimpleNamespace(**fields)

    def test_initial_known_windows_missing_ids_only(self):
        scanned = self.win(st_dev=0, st_ino=0)
        fresh = self.win()
        self.assertTrue(graph._same_windows_entry_metadata(scanned, fresh))
        self.assertTrue(graph._same_windows_entry_metadata(fresh, fresh))
        # Unknown/partial identity on a path or handle is not the special case.
        self.assertFalse(graph._same_windows_entry_metadata(scanned, scanned))
        self.assertFalse(graph._same_windows_entry_metadata(self.win(st_dev=0), fresh))
        self.assertFalse(graph._same_windows_entry_metadata(fresh, self.win(st_ino=100)))
        self.assertFalse(graph._same_cross_metadata(scanned, fresh, windows=True))
        self.assertFalse(graph._same_cross_metadata(scanned, scanned, windows=True))
        # A zero volume number with a known inode is still compared exactly.
        self.assertTrue(graph._same_cross_metadata(self.win(st_dev=0), self.win(st_dev=0), windows=True))
        self.assertFalse(graph._same_cross_metadata(self.win(st_dev=0), self.win(st_dev=0, st_ino=100), windows=True))
        self.assertFalse(graph._same_cross_metadata(self.win(st_dev=0), fresh, windows=True))

    def test_windows_same_api_ctime_lock_but_cross_api_creation_vs_change(self):
        for modern in (False, True):
            with self.subTest(modern=modern):
                # Modern Windows path and descriptor APIs may expose different
                # raw ctime meanings; compare explicit birthtime across APIs.
                # Python 3.10/3.11 omit birthtime and both used creation ctime,
                # so a different legacy creation time is not the same file.
                path = self.win(modern=modern, st_ctime_ns=456)
                handle = self.win(modern=modern, st_ctime_ns=789)
                self.assertTrue(graph._same_cross_metadata(path, path, windows=True))
                self.assertEqual(graph._same_cross_metadata(path, handle, windows=True), modern)
                self.assertFalse(graph._same_cross_metadata(path, handle, windows=False))
                self.assertTrue(graph._same_full_metadata(path, path, windows=True))
                self.assertFalse(graph._same_full_metadata(path, handle, windows=True))
                self.assertFalse(graph._same_full_metadata(handle, self.win(modern=modern, st_ctime_ns=790), windows=True))
        # Availability is itself significant even when the numeric timestamps match.
        self.assertFalse(graph._same_cross_metadata(self.win(), self.win(modern=False), windows=True))
        self.assertFalse(graph._same_cross_metadata(self.win(), self.win(st_birthtime_ns=999), windows=True))

    def test_windows_entry_refresh_still_checks_other_stable_fields(self):
        scanned = self.win(st_dev=0, st_ino=0)
        for field, bad in (("st_size", 13), ("st_mtime_ns", 124),
                           ("st_birthtime_ns", 999), ("st_mode", stat.S_IFDIR | 0o644)):
            with self.subTest(field=field):
                fresh = self.win(**{field: bad})
                self.assertFalse(graph._same_windows_entry_metadata(scanned, fresh))
                self.assertFalse(graph._same_cross_metadata(self.win(), fresh, windows=True))
        self.assertFalse(graph._same_windows_entry_metadata(scanned, self.win(modern=False)))
        # Python 3.10/3.11 path-side stat observations both expose creation
        # time as st_ctime, so it remains part of the initial scan refresh.
        legacy = self.win(modern=False, st_dev=0, st_ino=0)
        self.assertTrue(graph._same_windows_entry_metadata(legacy, self.win(modern=False)))
        self.assertFalse(graph._same_windows_entry_metadata(
            legacy, self.win(modern=False, st_ctime_ns=457)))

    def test_windows_reparse_even_with_regular_mode_is_not_ordinary_source(self):
        ordinary = self.win()
        for tag in (getattr(stat, "IO_REPARSE_TAG_SYMLINK", 0xA000000C),
                    getattr(stat, "IO_REPARSE_TAG_MOUNT_POINT", 0xA0000003)):
            with self.subTest(tag=tag):
                reparse = self.win(st_file_attributes=stat.FILE_ATTRIBUTE_REPARSE_POINT,
                                   st_reparse_tag=tag)
                self.assertTrue(graph._windows_reparse(reparse))
                self.assertFalse(graph._same_windows_entry_metadata(reparse, ordinary))
                self.assertFalse(graph._same_windows_entry_metadata(ordinary, reparse))
                self.assertFalse(graph._same_cross_metadata(ordinary, reparse, windows=True))
                self.assertFalse(graph._same_full_metadata(reparse, reparse, windows=True))
        self.assertFalse(graph._windows_reparse(ordinary))


if __name__ == "__main__":
    unittest.main()
