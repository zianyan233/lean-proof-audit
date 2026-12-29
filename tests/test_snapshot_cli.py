"""Mock subprocess tests for snapshot CLI validation. This is NOT a real Lean test."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
from test_compare import PROJECT, run_cli, declaration, snapshot
from leanproofaudit import cli
from leanproofaudit.models import InputError


@unittest.skipUnless(os.name == "posix", "mock Lean executable uses a POSIX script shim")
class SnapshotCliBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-driver-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.exporter = self.root / "MockExporter.lean"
        self.exporter.write_text("-- intentionally mocked, not compiled\n", encoding="utf-8")
        self.lean = self.root / "mock-lean"
        self.payload = snapshot(declaration(), lean_version="4.37.0+0123456789abcdef",
                                metadata={"module_declaration_counts": {"Audit": 1}})

    def driver(self, body, version='Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 0123456789abcdef, Release)'):
        src = f"#!{sys.executable}\nimport sys, json, time, os\n"
        src += f"if sys.argv[1:] == ['--version']:\n    print({version!r})\n    sys.exit(0)\n"
        src += body + "\n"
        self.lean.write_text(src, encoding="utf-8")
        self.lean.chmod(0o700)

    def invoke(self, *extra, module="Audit", code=0):
        p = run_cli("snapshot", "--lean", self.lean, "--exporter", self.exporter,
                    "--module", module, "--cwd", self.root, "--lean-path", self.root, *extra)
        self.assertEqual(p.returncode, code, (p.stdout, p.stderr))
        return p

    def test_exact_reported_version_and_module_match(self):
        self.driver(f"assert sys.argv[1] == '--run' and sys.argv[-1] == 'Audit'\n"
                    f"assert os.environ['LEAN_PATH'] == {str(self.root)!r}\n"
                    f"print({json.dumps(self.payload)!r})")
        p = self.invoke()
        self.assertEqual(json.loads(p.stdout), self.payload)

    def test_version_and_selected_module_mismatch_are_not_snapshots(self):
        wrong = snapshot(declaration(), lean_version="4.37.0+deadbeef")
        self.driver(f"print({json.dumps(wrong)!r})")
        self.assertFalse(self.invoke(code=2).stdout.strip())
        wrong = snapshot(declaration("Other.f", module="Other"),
                         modules=["Other"], lean_version=self.payload["lean_version"])
        self.driver(f"print({json.dumps(wrong)!r})")
        self.assertFalse(self.invoke(code=2).stdout.strip())

    def test_unknown_observation_retained_but_exit_two(self):
        incomplete = snapshot(declaration(axioms=None), lean_version=self.payload["lean_version"],
                              metadata={"module_declaration_counts": {"Audit": 1}})
        self.driver(f"print({json.dumps(incomplete)!r})")
        p = self.invoke(code=2)
        self.assertEqual(json.loads(p.stdout), incomplete)

    def test_empty_or_missing_module_counts_and_truncation_fail_closed(self):
        empty = snapshot(lean_version=self.payload["lean_version"],
                         metadata={"module_declaration_counts": {"Audit": 0}})
        self.driver(f"print({json.dumps(empty)!r})")
        self.invoke(code=2)
        for malformed in (
            snapshot(declaration(), lean_version=self.payload["lean_version"]),
            snapshot(declaration(), lean_version=self.payload["lean_version"],
                     metadata={"module_declaration_counts": {"Audit": 2}}),
        ):
            self.driver(f"print({json.dumps(malformed)!r})")
            self.invoke(code=2)
        for raw in ("", json.dumps(self.payload)[:-1]):
            self.driver(f"print({raw!r})")
            self.assertFalse(self.invoke(code=2).stdout.strip())
        self.exporter.unlink()
        self.driver(f"print({json.dumps(self.payload)!r})")
        self.assertFalse(self.invoke(code=2).stdout.strip())

    def test_unversioned_or_unexpected_exporter_stderr_fail_closed(self):
        self.driver(f"print({json.dumps(self.payload)!r})", version="Lean")
        self.assertFalse(self.invoke(code=2).stdout.strip())
        self.driver(f"print({json.dumps(self.payload)!r})\nprint('warning', file=sys.stderr)")
        self.assertFalse(self.invoke(code=2).stdout.strip())

    def test_nonzero_driver_exit_or_invalid_json_fail_closed(self):
        self.driver(f"print({json.dumps(self.payload)!r})\nsys.exit(1)")
        self.assertFalse(self.invoke(code=2).stdout.strip())
        self.driver("print('{broken')")
        self.assertFalse(self.invoke(code=2).stdout.strip())

    def test_timeout_and_invalid_module_name_fail_closed(self):
        self.driver("time.sleep(10)")
        p = self.invoke("--timeout", "1", code=2)
        self.assertIn("timed out", p.stderr)
        self.driver(f"print({json.dumps(self.payload)!r})")
        self.assertFalse(self.invoke(module="../outside", code=2).stdout.strip())

    def test_snapshot_output_existing_path_is_never_overwritten(self):
        self.driver(f"print({json.dumps(self.payload)!r})")
        dst = self.root / "existing.json"
        dst.write_text("original", encoding="utf-8")
        self.invoke("-o", dst, code=2)
        self.assertEqual(dst.read_text(encoding="utf-8"), "original")


class PortableSnapshotValidationTests(unittest.TestCase):
    """Exercise CLI validation without a platform-specific executable shim."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-portable-driver-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.lean = Path(sys.executable).resolve()
        self.exporter = self.root / "MockExporter.lean"
        self.exporter.write_text("-- test-only mock; never executed\n", encoding="utf-8")
        self.version = b"Lean (version 4.37.0, test-platform, commit 0123456789abcdef, Release)\n"
        self.payload = snapshot(declaration(), lean_version="4.37.0+0123456789abcdef",
                                metadata={"module_declaration_counts": {"Audit": 1}})

    def invoke(self, payload, errors=b"", *extra):
        raw = payload if isinstance(payload, bytes) else json.dumps(payload).encode("utf-8")
        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(cli, "_capture", side_effect=[(self.version, b""), (raw, errors)]) as capture:
            with redirect_stdout(stdout), redirect_stderr(stderr):
                code = cli.main(["snapshot", "--lean", str(self.lean), "--exporter", str(self.exporter),
                                 "--module", "Audit", "--cwd", str(self.root),
                                 "--lean-path", str(self.root), *extra])
        # Only the process boundary is mocked. CLI path, argument, version,
        # schema, count and output policy checks remain the real application.
        self.assertEqual(capture.call_count, 2)
        self.assertEqual(capture.call_args_list[0].args[0], [str(self.lean), "--version"])
        self.assertEqual(capture.call_args_list[1].args[0],
                         [str(self.lean), "--run", str(self.exporter), "Audit"])
        self.assertEqual(capture.call_args_list[1].args[2]["LEAN_PATH"], str(self.root))
        return code, stdout.getvalue(), stderr.getvalue()

    def test_valid_and_incomplete_snapshots_have_distinct_results(self):
        unknown = snapshot(declaration(axioms=None), lean_version=self.payload["lean_version"],
                           metadata={"module_declaration_counts": {"Audit": 1}})
        empty = snapshot(lean_version=self.payload["lean_version"],
                         metadata={"module_declaration_counts": {"Audit": 0}})
        for payload, expected in ((self.payload, 0), (unknown, 2), (empty, 2)):
            with self.subTest(expected=expected, declaration_count=len(payload["declarations"])):
                code, stdout, stderr = self.invoke(payload)
                self.assertEqual(code, expected, stderr)
                self.assertEqual(json.loads(stdout), payload)

    def test_malformed_mismatched_or_warning_output_never_passes(self):
        wrong_version = {**self.payload, "lean_version": "4.37.0+deadbeef"}
        wrong_module = snapshot(declaration("Other.f", module="Other"), modules=["Other"],
                                lean_version=self.payload["lean_version"],
                                metadata={"module_declaration_counts": {"Other": 1}})
        missing_counts = {key: val for key, val in self.payload.items() if key != "metadata"}
        wrong_counts = {**self.payload, "metadata": {"module_declaration_counts": {"Audit": 2}}}
        for payload, errors in ((wrong_version, b""), (wrong_module, b""),
                                (missing_counts, b""), (wrong_counts, b""),
                                (b"{broken", b""), (self.payload, b"warning")):
            with self.subTest(payload=payload, errors=errors):
                code, stdout, stderr = self.invoke(payload, errors)
                self.assertEqual(code, 2, stderr)
                self.assertEqual(stdout, "")
                self.assertTrue(stderr.strip())

    def test_existing_output_file_is_not_overwritten(self):
        dst = self.root / "existing.json"
        dst.write_text("original", encoding="utf-8")
        code, stdout, stderr = self.invoke(self.payload, b"", "-o", str(dst))
        self.assertEqual(code, 2, stderr)
        self.assertEqual(stdout, "")
        self.assertEqual(dst.read_text(encoding="utf-8"), "original")


    def test_expected_module_root_passed_canonicalized_to_bundled_exporter(self):
        root = self.root / "build with spaces"
        root.mkdir()
        raw = json.dumps(self.payload).encode("utf-8")
        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(cli, "_capture", side_effect=[(self.version, b""), (raw, b"")]) as capture:
            with redirect_stdout(stdout), redirect_stderr(stderr):
                code = cli.main(["snapshot", "--lean", str(self.lean),
                                 "--module", "Audit", "--cwd", str(self.root),
                                 "--lean-path", str(self.root),
                                 "--expect-module-root", root.name])
        self.assertEqual(code, 0, stderr.getvalue())
        self.assertEqual(json.loads(stdout.getvalue()), self.payload)
        self.assertEqual(capture.call_count, 2)
        self.assertEqual(capture.call_args_list[1].args[0],
                         [str(self.lean), "--run", str((PROJECT / "src/leanproofaudit/Export.lean").resolve()),
                          "--expect-module-root", str(root.resolve()), "Audit"])
        # The expectation is not an implicit search-path edit.
        self.assertEqual(capture.call_args_list[1].args[2]["LEAN_PATH"], str(self.root))

    def test_expected_module_root_rejects_missing_file_and_custom_exporter(self):
        output = self.root / "not-created.json"
        for extra, diagnostic in (
            (["--expect-module-root", "missing"], "expected module root"),
            (["--expect-module-root", self.exporter.name], "expected module root"),
            (["--expect-module-root", str(self.root), "--exporter", str(self.exporter)],
             "requires the bundled exporter"),
        ):
            with self.subTest(extra=extra):
                stdout, stderr = io.StringIO(), io.StringIO()
                with patch.object(cli, "_capture") as capture:
                    with redirect_stdout(stdout), redirect_stderr(stderr):
                        code = cli.main(["snapshot", "--lean", str(self.lean),
                                         "--module", "Audit", "--cwd", str(self.root),
                                         "-o", str(output), *extra])
                self.assertEqual(code, 2)
                self.assertEqual(stdout.getvalue(), "")
                self.assertIn(diagnostic, stderr.getvalue())
                self.assertFalse(output.exists())
                capture.assert_not_called()


class PortableProcessCaptureTests(unittest.TestCase):
    """Exercise the actual bounded subprocess helper with Python argv, not Lean."""

    def capture(self, code, timeout=5):
        return cli._capture([sys.executable, "-B", "-c", code], Path.cwd(),
                            os.environ.copy(), timeout, 4096)

    def test_raw_utf8_output_and_nonzero_exit(self):
        raw, errors = self.capture("import sys; sys.stdout.buffer.write(bytes.fromhex('e4b8ad')); "
                                   "sys.stderr.buffer.write(b'diagnostic')")
        self.assertEqual(raw, "中".encode("utf-8"))
        self.assertEqual(errors, b"diagnostic")
        with self.assertRaisesRegex(InputError, "exited 7"):
            self.capture("import sys; sys.stdout.buffer.write(b'partial'); sys.exit(7)")

    def test_timeout_is_not_success(self):
        with self.assertRaisesRegex(InputError, "timed out"):
            self.capture("import time; time.sleep(10)", timeout=1)


if __name__ == "__main__":
    unittest.main()
