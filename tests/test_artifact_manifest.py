"""Portable artifact-manifest tests: dummy bytes, not executable Lean artifacts."""

from contextlib import redirect_stderr, redirect_stdout
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from leanproofaudit import cli
from leanproofaudit.artifacts import selected_artifact_manifest
from leanproofaudit.models import InputError, parse_snapshot
from test_compare import declaration, snapshot

_VERSION = b"Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 0123456789abcdef, Release)\n"


class ArtifactManifestTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-artifacts-")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.primary = self.root / "Audit.olean"
        self.primary.write_bytes(b"primary artifact")
        self.private = self.root / "Audit.olean.private"
        self.private.write_bytes(b"private artifact")
        self.payload = snapshot(declaration(), lean_version="4.37.0+0123456789abcdef",
                                metadata={"module_declaration_counts": {"Audit": 1}})

    def invoke(self, *extra, before_export=None, code=0):
        calls = []

        def capture(argv, *_):
            calls.append(argv)
            if argv[1] == "--version":
                return _VERSION, b""
            self.assertEqual(argv[-2:], [str(self.root), "Audit"])
            self.assertEqual(argv[-3], "--expect-module-root")
            if before_export is not None:
                before_export()
            return json.dumps(self.payload).encode(), b""

        out, err = io.StringIO(), io.StringIO()
        with patch.object(cli, "_capture", side_effect=capture):
            with redirect_stdout(out), redirect_stderr(err):
                result = cli.main(["snapshot", "--lean", sys.executable,
                                   "--cwd", str(self.root), "--module", "Audit", *extra])
        self.assertEqual(result, code, (out.getvalue(), err.getvalue()))
        return out.getvalue(), err.getvalue(), calls

    def measure(self, value):
        return {"sha256": hashlib.sha256(value).hexdigest(), "size_bytes": len(value)}

    def test_optional_manifest_exact_deterministic_and_default_unchanged(self):
        opts = ("--expect-module-root", ".")
        plain, _, _ = self.invoke(*opts)
        self.assertEqual(json.loads(plain), self.payload)
        observed, _, calls = self.invoke(*opts, "--record-artifact-manifest")
        self.assertEqual(len(calls), 2)
        self.assertEqual(observed, self.invoke(*opts, "--record-artifact-manifest")[0])
        report = json.loads(observed)
        manifest = report["metadata"].pop("selected_artifact_manifest")
        self.assertEqual(manifest, {"algorithm": "sha256", "modules": {"Audit": {
            "olean": self.measure(b"primary artifact"),
            "olean.private": self.measure(b"private artifact"),
        }}})
        self.assertEqual(report, self.payload)
        self.assertNotIn(str(self.root), observed)

    def test_changed_removed_and_added_facets_reject_without_output(self):
        opts = ("--expect-module-root", ".", "--record-artifact-manifest")
        for case, mutate in (
            ("changed", lambda: self.private.write_bytes(b"other private!!!")),
            ("removed", self.private.unlink),
            ("added", lambda: (self.root / "Audit.olean.server").write_bytes(b"server")),
        ):
            with self.subTest(case=case):
                self.private.write_bytes(b"private artifact")
                candidate = self.root / "result.json"
                out, err, _ = self.invoke(*opts, "-o", str(candidate),
                                          before_export=mutate, code=2)
                self.assertEqual(out, "")
                self.assertIn("manifest changed during snapshot export", err)
                self.assertFalse(candidate.exists())

    def test_missing_primary_and_invalid_flag_combinations(self):
        for flags in (
            ("--record-artifact-manifest",),
            ("--record-artifact-manifest", "--expect-module-root", ".",
             "--exporter", str(self.root / "Other.lean")),
        ):
            with self.subTest(flags=flags):
                out, err, calls = self.invoke(*flags, code=2)
                self.assertEqual(out, "")
                self.assertIn("requires --expect-module-root and the bundled exporter", err)
                self.assertFalse(calls)
        self.primary.unlink()
        out, err, calls = self.invoke("--expect-module-root", ".", "--record-artifact-manifest",
                                      code=2)
        self.assertEqual(out, "")
        self.assertIn("primary artifact is missing", err)
        self.assertEqual(len(calls), 1)  # Only --version; no mocked import.
        # A directory or FIFO named like a selected artifact is not opened.
        self.primary.mkdir()
        out, err, calls = self.invoke("--expect-module-root", ".", "--record-artifact-manifest",
                                      code=2)
        self.assertEqual(out, "")
        self.assertIn("not an ordinary file", err)
        self.assertEqual(len(calls), 1)
        self.primary.rmdir()
        if os.name == "posix":
            os.mkfifo(self.primary)
            out, err, calls = self.invoke("--expect-module-root", ".",
                                          "--record-artifact-manifest", code=2)
            self.assertEqual(out, "")
            self.assertIn("not an ordinary file", err)
            self.assertEqual(len(calls), 1)

    def test_redirected_optional_facet_is_rejected_before_export(self):
        outside = self.root / "Other.olean.private"
        outside.write_bytes(self.private.read_bytes())
        self.private.unlink()
        try:
            self.private.symlink_to(outside)
        except OSError as exc:
            if sys.platform == "win32" and getattr(exc, "winerror", None) == 1314:
                self.skipTest(f"Windows symlink privilege unavailable: {exc}")
            raise
        out, err, calls = self.invoke("--expect-module-root", ".", "--record-artifact-manifest",
                                      code=2)
        self.assertEqual(out, "")
        self.assertIn("redirected or not an ordinary file", err)
        self.assertEqual(len(calls), 1)
        # An ordinary file beneath a redirected parent is also rejected.
        self.private.unlink()
        destination = self.root / "Actual"
        destination.mkdir()
        (destination / "Child.olean").write_bytes(b"trusted artifact")
        (self.root / "Redirect").symlink_to(destination, target_is_directory=True)
        with self.assertRaisesRegex(InputError, "redirected or not an ordinary file"):
            selected_artifact_manifest(self.root, ["Redirect.Child"])

    def test_multiple_modules_and_adjacent_parts_sorted_no_extra_inventory(self):
        nested = self.root / "Réseau"
        nested.mkdir()
        (nested / "Δ₁.olean").write_bytes(b"unicode")
        (nested / "Δ₁.ir.sig").write_bytes(b"sig")
        (nested / "Δ₁.ir").write_bytes(b"ir")
        (nested / "Unselected.olean").write_bytes(b"unselected")
        observed = selected_artifact_manifest(self.root, ("Réseau.Δ₁", "Audit"))
        self.assertEqual(list(observed["modules"]), ["Audit", "Réseau.Δ₁"])
        self.assertEqual(observed["modules"]["Réseau.Δ₁"], {
            "olean": self.measure(b"unicode"), "ir.sig": self.measure(b"sig"),
            "ir": self.measure(b"ir"),
        })
        self.assertEqual(selected_artifact_manifest(self.root, ("Audit", "Réseau.Δ₁")), observed)

    def test_manifest_schema_rejects_corrupt_or_mismatched_reports(self):
        good = copy.deepcopy(self.payload)
        good["metadata"]["selected_artifact_manifest"] = selected_artifact_manifest(
            self.root, ["Audit"])
        self.assertEqual(parse_snapshot(good).to_dict(), good)
        for mutate in (
            lambda m: m.update(algorithm="md5"),
            lambda m: m["modules"].pop("Audit"),
            lambda m: m["modules"].update(Other=m["modules"]["Audit"]),
            lambda m: m["modules"]["Audit"].pop("olean"),
            lambda m: m["modules"]["Audit"].update(unknown=self.measure(b"x")),
            lambda m: m["modules"]["Audit"]["olean"].update(sha256="G" * 64),
            lambda m: m["modules"]["Audit"]["olean"].update(size_bytes=-1),
            lambda m: m["modules"]["Audit"]["olean"].update(size_bytes=True),
        ):
            bad = copy.deepcopy(good)
            mutate(bad["metadata"]["selected_artifact_manifest"])
            with self.assertRaises(InputError):
                parse_snapshot(bad)


if __name__ == "__main__":
    unittest.main()
