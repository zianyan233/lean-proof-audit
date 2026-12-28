"""Mock subprocess tests for snapshot CLI validation. This is NOT a real Lean test."""
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from test_compare import run_cli, declaration, snapshot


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


if __name__ == "__main__":
    unittest.main()
