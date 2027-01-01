"""Trusted Windows CI: actual source-header plans, no Lean invocation."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest


PROJECT = Path(__file__).resolve().parents[1]
STAT_FIELDS = ("st_dev", "st_ino", "st_mode", "st_size", "st_mtime_ns",
               "st_ctime_ns", "st_birthtime_ns", "st_file_attributes", "st_reparse_tag")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def arch_name(value: str) -> str:
    value = value.lower()
    if value in {"amd64", "x86_64", "x64"}:
        return "x64"
    if value in {"arm64", "aarch64"}:
        return "arm64"
    return value


def print_metadata(root: Path, source: Path) -> None:
    # Use only the generated fixture, and do not print runner paths or settings.
    with os.scandir(root) as entries:
        scanned = next(entry.stat(follow_symlinks=False) for entry in entries
                       if entry.name == source.name)
    path_stat = source.lstat()
    with source.open("rb") as stream:
        handle_stat = os.fstat(stream.fileno())
    metadata = {
        label: {field: getattr(st, field, None) for field in STAT_FIELDS}
        for label, st in (("direntry", scanned), ("lstat", path_stat), ("fstat", handle_stat))
    }
    print("Synthetic A.lean metadata:", json.dumps(metadata, sort_keys=True), flush=True)


def run_plan(root: Path, changed: str, *, code: int, label: str) -> dict:
    env = os.environ.copy()
    env.update({"PYTHONPATH": str(PROJECT / "src"), "PYTHONDONTWRITEBYTECODE": "1",
                "PYTHONUTF8": "1", "PYTHONNOUSERSITE": "1"})
    for name in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH",
                 "LEANPROOFAUDIT_TEST_LEAN"):
        env.pop(name, None)
    process = subprocess.run(
        [sys.executable, "-B", "-m", "leanproofaudit", "plan",
         "--source-root", str(root), "--changed", changed],
        cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30,
    )
    # A successful plan is a real CLI subprocess result, not a simulated report.
    try:
        out = json.loads(process.stdout.decode("utf-8"))
    except (UnicodeError, json.JSONDecodeError) as exc:
        raise RuntimeError(f"{label}: no valid UTF-8 plan JSON (exit {process.returncode})") from exc
    require(isinstance(out, dict), f"{label}: expected plan JSON object")
    issue_codes = [issue.get("code") for issue in out.get("issues", [])]
    require(process.returncode == code,
            f"{label}: expected exit {code}, got {process.returncode}; issues={issue_codes}")
    require(out.get("schema") == "leanproofaudit.plan/v1", f"{label}: wrong schema")
    require(out.get("status") == ("complete" if code == 0 else "incomplete"),
            f"{label}: wrong status")
    require(out.get("result") == ("pass" if code == 0 else "indeterminate"),
            f"{label}: wrong result")
    require(out.get("complete") is (code == 0), f"{label}: wrong completeness")
    require(out.get("source_roots") == [str(root)], f"{label}: wrong source roots")
    require(out.get("changed") == ["A"] and out.get("affected") == ["A", "B"],
            f"{label}: wrong changed or affected modules")
    scope = out.get("scope", {})
    require(scope.get("runtime_dependencies") == "not-inspected" and
            scope.get("implicit_init") == "not-included" and
            scope.get("body_validation") == "not-performed",
            f"{label}: unexpected plan scope")
    return out


def verify_graph(out: dict, root: Path, *, missing: bool, symlink: bool = False) -> None:
    rows = out["modules"]
    modules = {row["name"]: row for row in rows}
    require(len(rows) == 2 and set(modules) == {"A", "B"}, "wrong source inventory")
    expected_imports = {
        "A": [],
        "B": [{"module": "A", "modifiers": [], "line": 2}],
    }
    if missing:
        expected_imports["B"].append({"module": "Outside.Module", "modifiers": [], "line": 3})
    for name, row in modules.items():
        require(row["path"] == str(root / f"{name}.lean"), f"wrong source path for {name}")
        require(row["complete"] is True and row["prelude"] is True and
                row["module_mode"] is False and row["imports"] == expected_imports[name],
                f"wrong source header for {name}")
    expected_unresolved = ([{"module": "Outside.Module", "importers": ["B"]}] if missing else [])
    require(out["unresolved_external"] == expected_unresolved, "wrong external import report")
    if symlink:
        require(len(out["issues"]) == 1 and out["issues"][0]["code"] == "symlink_skipped",
                "symlink must produce the explicit skip issue")
    else:
        require(out["issues"] == [], "unexpected source scan issues")
    require(out["counts"] == {
        "source_records": 2, "unique_modules": 2, "changed": 1, "affected": 2,
        "unresolved_external": int(missing), "issues": int(symlink),
    }, "wrong plan counts")


def fixture_smoke() -> None:
    with tempfile.TemporaryDirectory(prefix="leanproofaudit-windows-") as directory:
        parent = Path(directory).resolve()
        root = parent / "src"
        root.mkdir()
        a, b = root / "A.lean", root / "B.lean"
        a.write_bytes(b"prelude\n")
        ordinary_b = b"prelude\nimport A\n"
        b.write_bytes(ordinary_b)
        print_metadata(root, a)

        first = None
        # Verify module name, relative path, absolute scanned path, and repeat.
        for label, changed in (("module", "A"), ("relative path", "A.lean"),
                               ("absolute path", str(a)), ("repeat", "A")):
            out = run_plan(root, changed, code=0, label=label)
            verify_graph(out, root, missing=False)
            if first is None:
                first = out
            else:
                require(out == first, f"{label}: plan is not deterministic")
        print("PASS: ordinary A/B sources, exact B imports A, all path forms, repeat", flush=True)

        b.write_bytes(ordinary_b + b"import Outside.Module\n")
        out = run_plan(root, "A", code=2, label="unresolved import")
        verify_graph(out, root, missing=True)
        print("PASS: unresolved import is explicit and exits 2", flush=True)
        b.write_bytes(ordinary_b)

        # This case is isolated: an unavailable symlink privilege must never
        # hide the ordinary source or unresolved-import regression above.
        outside = parent / "Outside.lean"
        outside.write_bytes(b"prelude\nimport SecretOutsideRoot\n")
        link = root / "Leaked.lean"
        try:
            link.symlink_to(outside, target_is_directory=False)
        except OSError as exc:
            if os.name != "nt" or getattr(exc, "winerror", None) != 1314:
                raise
            print("SKIP: isolated symlink probe (Windows privilege not held, error 1314)",
                  flush=True)
        else:
            require(link.is_symlink(), "symlink creation did not produce a link")
            out = run_plan(root, "A", code=2, label="symlink")
            verify_graph(out, root, missing=False, symlink=True)
            require("SecretOutsideRoot" not in json.dumps(out),
                    "planner unexpectedly inspected the symlink target")
            print("PASS: symlink target excluded, exit 2", flush=True)


def portable_suites() -> None:
    """Run the planner and synthetic comparison suites, never native Lean tests."""
    sys.path[:0] = [str(PROJECT / "src"), str(PROJECT / "tests")]
    targets = (
        "test_graph.GraphPlanningTests",
        "test_graph_metadata.WindowsMetadataModelTests",
        "test_graph_path_alias.ChangedPathAliasTests",
        "test_compare.ComparePolicyTests",
        "test_snapshot_cli.PortableSnapshotValidationTests",
        "test_snapshot_cli.PortableProcessCaptureTests",
        "test_artifact_manifest.ArtifactManifestTests",
    )
    allowed_skips = {
        "test_graph.GraphPlanningTests.test_symlink_cannot_traverse_outside_declared_roots",
        "test_compare.ComparePolicyTests.test_output_no_clobber_existing_symlink",
        "test_compare.ComparePolicyTests.test_output_no_clobber_dangling_symlink",
        "test_artifact_manifest.ArtifactManifestTests.test_redirected_optional_facet_is_rejected_before_export",
    }
    required = {
        "test_graph.GraphPlanningTests.test_native_two_file_plan_and_unresolved_import",
        "test_graph_metadata.WindowsMetadataModelTests.test_initial_known_windows_missing_ids_only",
        "test_graph_metadata.WindowsMetadataModelTests.test_windows_same_api_ctime_lock_but_cross_api_creation_vs_change",
        "test_graph_metadata.WindowsMetadataModelTests.test_windows_entry_refresh_still_checks_other_stable_fields",
        "test_graph_metadata.WindowsMetadataModelTests.test_windows_reparse_even_with_regular_mode_is_not_ordinary_source",
        "test_graph_path_alias.ChangedPathAliasTests.test_ordinary_paths_and_module_names_still_match",
        "test_compare.ComparePolicyTests.test_output_no_clobber_existing_file",
        "test_compare.ComparePolicyTests.test_deterministic_report_and_file_output",
        "test_snapshot_cli.PortableSnapshotValidationTests.test_valid_and_incomplete_snapshots_have_distinct_results",
        "test_snapshot_cli.PortableSnapshotValidationTests.test_malformed_mismatched_or_warning_output_never_passes",
        "test_snapshot_cli.PortableSnapshotValidationTests.test_existing_output_file_is_not_overwritten",
        "test_snapshot_cli.PortableProcessCaptureTests.test_raw_utf8_output_and_nonzero_exit",
        "test_snapshot_cli.PortableProcessCaptureTests.test_timeout_is_not_success",
        "test_artifact_manifest.ArtifactManifestTests.test_optional_manifest_exact_deterministic_and_default_unchanged",
        "test_artifact_manifest.ArtifactManifestTests.test_changed_removed_and_added_facets_reject_without_output",
    } | allowed_skips

    def names_of(suite):
        for test in suite:
            if isinstance(test, unittest.TestSuite):
                yield from names_of(test)
            else:
                yield test.id()

    suite = unittest.defaultTestLoader.loadTestsFromNames(targets)
    names = list(names_of(suite))
    require(len(names) == len(set(names)) and required <= set(names),
            "portable test inventory is missing required or contains duplicate tests")
    results = unittest.TextTestRunner(verbosity=2).run(suite)
    require(results.testsRun == len(names) and results.wasSuccessful() and
            not results.expectedFailures and not results.unexpectedSuccesses,
            "portable suite did not pass every registered non-skipped test")
    for test, reason in results.skipped:
        require(test.id() in allowed_skips and
                reason.startswith("Windows symlink privilege unavailable:"),
                f"unexpected Windows test skip: {test.id()}")
    print(f"Portable synthetic suites: {results.testsRun - len(results.skipped)} passed; "
          f"{len(results.skipped)} isolated symlink-privilege skips", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--arch", required=True, choices=("x64", "arm64"))
    args = parser.parse_args()
    require(platform.system() == "Windows", "this CI entry point requires Windows")
    require(arch_name(platform.machine()) == args.arch and
            arch_name(os.environ["RUNNER_ARCH"]) == args.arch,
            "Python process or runner architecture mismatch")
    require(sys.version_info[:3] == (3, 13, 17), "unexpected Windows CI Python version")
    print(f"Windows planner smoke: native {args.arch}, Python {platform.python_version()}",
          flush=True)
    fixture_smoke()
    portable_suites()


if __name__ == "__main__":
    main()
