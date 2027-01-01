"""Command-line frontend; no automatic builds, downloads, or shell execution."""

from __future__ import annotations

import argparse
from importlib.resources import as_file, files
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Sequence

from . import __version__
from .models import InputError, MAX_JSON_BYTES, load_snapshot, parse_snapshot, parse_snapshot_json

PROGRAM = "lean-proof-audit"
_STDERR_LIMIT = 1024 * 1024
_VERSION_RE = re.compile(r"Lean \(version ([^,\r\n]+), [^,\r\n]+, commit ([0-9a-f]{7,64}), [^)\r\n]+\)")


def _positive_timeout(value: str) -> int:
    try:
        seconds = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("timeout must be an integer number of seconds") from exc
    if not 1 <= seconds <= 600:
        raise argparse.ArgumentTypeError("timeout must be between 1 and 600 seconds")
    return seconds


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog=PROGRAM, allow_abbrev=False,
        description="Audit trusted, built Lean 4 snapshots and explicit source import graphs.",
        epilog="This is a structural audit aid, not a proof checker or sandbox.",
    )
    parser.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)

    snap = sub.add_parser("snapshot", allow_abbrev=False,
                          help="export declarations from explicitly selected, already-built Lean modules")
    snap.add_argument("--lean", type=Path, required=True,
                      help="path to the exact installed Lean binary (not an elan shim)")
    snap.add_argument("--exporter", type=Path,
                      help="override the bundled trusted Export.lean script with an explicit path")
    snap.add_argument("--module", action="append", required=True, metavar="MODULE",
                      help="exact module name; repeat for multiple modules")
    snap.add_argument("--cwd", type=Path, help="working directory for Lean (default: current directory)")
    snap.add_argument("--lean-path", metavar="PATHS",
                      help="explicit Lean artifact search directories separated by the platform path separator")
    snap.add_argument("--expect-module-root", type=Path, metavar="DIR",
                      help="require selected primary .olean paths under this build root (bundled exporter only)")
    snap.add_argument("--record-artifact-manifest", action="store_true",
                      help="record selected adjacent artifact SHA-256 digests and sizes "
                           "(requires --expect-module-root and the bundled exporter)")
    snap.add_argument("--timeout", type=_positive_timeout, default=120, metavar="SECONDS",
                      help="per subprocess time limit, 1–600 (default: 120)")
    snap.add_argument("-o", "--output", type=Path, metavar="FILE",
                      help="create a new JSON file, or '-' for stdout (default)")

    comp = sub.add_parser("compare", allow_abbrev=False,
                          help="compare the representations and reachable axioms of two snapshots")
    comp.add_argument("baseline", type=Path, metavar="BASE")
    comp.add_argument("candidate", type=Path, metavar="NEW")
    comp.add_argument("--strict-private", action="store_true",
                      help="also enforce preservation of private and internal declarations")
    comp.add_argument("--strict-axioms", action="store_true",
                      help="reject all candidate nonallowlisted reachable axioms, including existing dependencies")
    comp.add_argument("--allow-axiom", action="append", default=[], metavar="NAME",
                      help="add an explicit allowed axiom; repeat as needed (sorryAx cannot be allowed)")
    comp.add_argument("--expect-removal", action="append", default=[], metavar="NAME",
                      help="permit one exact old declaration's removal; repeat, each must be removed")
    comp.add_argument("-o", "--output", type=Path, metavar="FILE",
                      help="create a new JSON report, or '-' for stdout (default)")

    plan = sub.add_parser("plan", allow_abbrev=False,
                          help="plan affected modules using explicit source import headers")
    plan.add_argument("--source-root", action="append", type=Path, required=True, metavar="DIR",
                      help="source root with paths relative to module names; repeat for multiple roots")
    plan.add_argument("--changed", action="append", required=True, metavar="FILE_OR_MODULE",
                      help="changed Lean file or exact module name; repeat for multiple changes")
    plan.add_argument("--rebuild-batches", action="store_true",
                      help="group affected modules in dependency-first batches (null if incomplete)")
    plan.add_argument("-o", "--output", type=Path, metavar="FILE",
                      help="create a new JSON report, or '-' for stdout (default)")
    return parser


def _existing_file(path: Path, description: str, *, executable: bool = False) -> Path:
    try:
        actual = path.expanduser().resolve(strict=True)
    except (OSError, RuntimeError) as exc:
        raise InputError(f"{description} does not resolve to an existing file: {path}") from exc
    if not actual.is_file() or (executable and not os.access(actual, os.X_OK)):
        raise InputError(f"{description} is not a usable {'executable' if executable else 'file'}: {path}")
    return actual


def _existing_directory(path: Path, description: str) -> Path:
    try:
        actual = path.expanduser().resolve(strict=True)
    except (OSError, RuntimeError) as exc:
        raise InputError(f"{description} does not resolve to an existing directory: {path}") from exc
    if not actual.is_dir():
        raise InputError(f"{description} is not a directory: {path}")
    return actual


def _module_names(values: Sequence[str]) -> tuple[str, ...]:
    for value in values:
        if (not value or value.startswith("-") or any(c in value for c in ("/", "\\", "\x00"))
                or any(c.isspace() for c in value)
                or any(not part for part in value.split("."))):
            raise InputError(f"invalid exact module name: {value!r}")
    if len(set(values)) != len(values):
        raise InputError("duplicate selected module")
    return tuple(sorted(values))


def _lean_environment(value: str | None, cwd: Path) -> dict[str, str]:
    env = dict(os.environ)
    # Do not accidentally mix artifact roots or a sysroot from a different
    # shell session. The explicit executable supplies its own standard sysroot.
    for key in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH"):
        env.pop(key, None)
    if value is not None:
        parts = value.split(os.pathsep)
        if any(not p for p in parts):
            raise InputError("--lean-path contains an empty directory component")
        paths = []
        for part in parts:
            p = Path(part).expanduser()
            if not p.is_absolute():
                p = cwd / p
            paths.append(str(_existing_directory(p, "Lean search root")))
        env["LEAN_PATH"] = os.pathsep.join(paths)
    return env


def _kill_process(proc: subprocess.Popen[bytes]) -> None:
    # A subprocess may be trusted but accidentally stuck. On POSIX it owns a
    # fresh process group; only that group is stopped. This is not a sandbox.
    try:
        if os.name == "posix":
            os.killpg(proc.pid, signal.SIGKILL)
        else:
            proc.kill()
    except ProcessLookupError:
        pass
    except OSError:
        if proc.poll() is None:
            proc.kill()


def _capture(args: list[str], cwd: Path, env: dict[str, str], timeout: int,
             stdout_limit: int) -> tuple[bytes, bytes]:
    """Invoke argv directly; bound captured output without disk or a shell."""
    proc = subprocess.Popen(
        args, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, start_new_session=(os.name == "posix"),
    )
    assert proc.stdout is not None and proc.stderr is not None
    failure = threading.Event()
    problems: list[str] = []
    stdout = bytearray()
    stderr = bytearray()

    def drain(stream: Any, target: bytearray, limit: int, label: str) -> None:
        try:
            # read1 is available on buffered subprocess pipes. Unlike a large
            # blocking read, it can return as soon as one chunk is present.
            while block := stream.read1(65536):
                if len(target) + len(block) > limit:
                    problems.append(f"{label} exceeded the {limit}-byte limit")
                    failure.set()
                    return
                target.extend(block)
        except OSError as exc:
            problems.append(f"{label} capture failed: {exc}")
            failure.set()
        finally:
            stream.close()

    threads = [
        threading.Thread(target=drain, args=(proc.stdout, stdout, stdout_limit, "stdout"), daemon=True),
        threading.Thread(target=drain, args=(proc.stderr, stderr, _STDERR_LIMIT, "stderr"), daemon=True),
    ]
    for thread in threads:
        thread.start()
    deadline = time.monotonic() + timeout
    try:
        while proc.poll() is None or any(t.is_alive() for t in threads):
            remaining = deadline - time.monotonic()
            if problems or remaining <= 0:
                _kill_process(proc)
                proc.wait(timeout=5)
                raise InputError("; ".join(problems) or f"Lean subprocess timed out after {timeout}s")
            failure.wait(min(0.05, remaining))
        if problems:
            raise InputError("; ".join(problems))
        rc = proc.wait()
        if rc != 0:
            snippet = bytes(stderr or stdout).decode("utf-8", errors="replace").strip()[:2000]
            suffix = f": {snippet}" if snippet else ""
            raise InputError(f"Lean subprocess exited {rc}{suffix}")
        return bytes(stdout), bytes(stderr)
    except BaseException:
        if proc.poll() is None or any(t.is_alive() for t in threads):
            _kill_process(proc)
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
        raise


def _snapshot(args: argparse.Namespace) -> dict[str, Any]:
    if args.record_artifact_manifest and (
        args.expect_module_root is None or args.exporter is not None
    ):
        raise InputError("--record-artifact-manifest requires --expect-module-root "
                         "and the bundled exporter")
    if args.exporter is not None:
        if args.expect_module_root is not None:
            raise InputError("--expect-module-root requires the bundled exporter; omit --exporter")
        return _snapshot_from_exporter(args, args.exporter)
    resource = files("leanproofaudit").joinpath("Export.lean")
    if not resource.is_file():
        raise InputError("bundled Lean exporter is missing; reinstall or supply --exporter")
    # The resource may be stored in a zip. Keep the provided filesystem path
    # alive for the entire trusted Lean subprocess invocation.
    with as_file(resource) as path:
        return _snapshot_from_exporter(args, path)


def _snapshot_from_exporter(args: argparse.Namespace, exporter_path: Path) -> dict[str, Any]:
    lean = _existing_file(args.lean, "Lean binary", executable=True)
    exporter = _existing_file(exporter_path, "Lean exporter")
    if exporter.suffix != ".lean":
        raise InputError("--exporter must identify a .lean source file")
    cwd = _existing_directory(args.cwd or Path.cwd(), "Lean working directory")
    modules = _module_names(args.module)
    env = _lean_environment(args.lean_path, cwd)
    exporter_args: list[str] = []
    expected: Path | None = None
    if args.expect_module_root is not None:
        root = args.expect_module_root.expanduser()
        if not root.is_absolute():
            root = cwd / root
        expected = _existing_directory(root, "expected module root")
        exporter_args = ["--expect-module-root", str(expected)]

    output, errors = _capture([str(lean), "--version"], cwd, env, args.timeout, 65536)
    if errors.strip():
        raise InputError("Lean --version wrote unexpected stderr")
    try:
        version_line = output.decode("utf-8").strip()
    except UnicodeError as exc:
        raise InputError("cannot decode Lean --version output") from exc
    match = _VERSION_RE.fullmatch(version_line)
    if match is None:
        raise InputError("Lean --version did not report an exact release version and commit")
    version, commit = match.groups()
    exact = f"{version}+{commit}"
    artifact_before = None
    if args.record_artifact_manifest:
        from .artifacts import selected_artifact_manifest

        assert expected is not None
        artifact_before = selected_artifact_manifest(expected, modules)
    raw, errors = _capture(
        [str(lean), "--run", str(exporter), *exporter_args, *modules],
        cwd, env, args.timeout, MAX_JSON_BYTES,
    )
    if errors.strip():
        raise InputError(f"exporter wrote unexpected stderr: {errors.decode('utf-8', errors='replace')[:1000]}")
    snapshot = parse_snapshot_json(raw)
    if snapshot.lean_version != exact:
        raise InputError(f"snapshot toolchain identity disagrees with Lean --version (expected {exact})")
    if snapshot.modules != modules:
        raise InputError("snapshot selected modules disagree with the exact requested module list")
    if snapshot.metadata is None or "module_declaration_counts" not in snapshot.metadata:
        raise InputError("exporter omitted required per-module declaration counts")
    if snapshot.metadata.get("commit", commit) != commit:
        raise InputError("snapshot metadata commit disagrees with Lean --version")
    if snapshot.metadata.get("release_version", version) != version:
        raise InputError("snapshot metadata release version disagrees with Lean --version")
    data = snapshot.to_dict()
    if artifact_before is not None:
        assert expected is not None
        after = selected_artifact_manifest(expected, modules)
        if after != artifact_before:
            raise InputError("selected artifact manifest changed during snapshot export")
        if "selected_artifact_manifest" in data["metadata"]:
            raise InputError("exporter unexpectedly supplied a selected artifact manifest")
        data["metadata"]["selected_artifact_manifest"] = artifact_before
        return parse_snapshot(data).to_dict()
    return data


def _comparison(args: argparse.Namespace) -> dict[str, Any]:
    from .compare import DEFAULT_ALLOWED_AXIOMS, compare

    baseline = load_snapshot(args.baseline)
    candidate = load_snapshot(args.candidate)
    extra = set()
    for name in args.allow_axiom:
        if not name or name.strip() != name or "\x00" in name:
            raise InputError("allowed axiom names must be nonempty exact names")
        extra.add(name)
    return compare(baseline, candidate, strict_private=args.strict_private,
                   strict_axioms=args.strict_axioms,
                   allowed_axioms=set(DEFAULT_ALLOWED_AXIOMS) | extra,
                   expected_removals=args.expect_removal)


def _plan(args: argparse.Namespace) -> dict[str, Any]:
    from .graph import plan

    return plan(args.source_root, args.changed, rebuild_batches=args.rebuild_batches)


def _emit(data: dict[str, Any], output: Path | None) -> None:
    try:
        payload = (json.dumps(data, ensure_ascii=False, sort_keys=True,
                              allow_nan=False, indent=2) + "\n").encode("utf-8")
    except (TypeError, ValueError, UnicodeError) as exc:
        raise InputError(f"cannot encode JSON result: {exc}") from exc
    if len(payload) > MAX_JSON_BYTES:
        raise InputError("JSON result exceeds the 64 MiB output limit")
    if output is None or str(output) == "-":
        stream = getattr(sys.stdout, "buffer", None)
        if stream is not None:
            stream.write(payload)
            stream.flush()
        else:
            sys.stdout.write(payload.decode("utf-8"))
            sys.stdout.flush()
        return
    # Materialize in the destination directory, then link atomically without
    # replacing existing input or output files (including dangling symlinks).
    destination = output.expanduser().absolute()
    if destination.exists() or destination.is_symlink():
        raise InputError(f"output already exists; choose a new path: {output}")
    tmp: str | None = None
    try:
        with tempfile.NamedTemporaryFile(mode="wb", dir=destination.parent,
                                         prefix=".leanproofaudit-", delete=False) as stream:
            tmp = stream.name
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        os.link(tmp, destination)
    except FileExistsError as exc:
        raise InputError(f"output already exists; choose a new path: {output}") from exc
    except OSError as exc:
        raise InputError(f"could not create output {output}: {exc}") from exc
    finally:
        if tmp is not None:
            os.unlink(tmp)


def main(argv: Sequence[str] | None = None) -> int:
    """Run CLI. Exit 0 success, 1 policy violations, 2 indeterminate/operational errors."""
    args = _parser().parse_args(argv)
    try:
        if args.command == "snapshot":
            data = _snapshot(args)
            # A well-formed partial observation is useful evidence, but
            # unresolved fields cannot be reported as successful verification.
            incomplete = sum(
                d["visibility"] == "unknown" or d["kind"] == "other" or d["axioms"] is None
                or (d["kind"] in {"definition", "opaque"} and d["value_repr"] is None)
                for d in data["declarations"]
            )
            emitted_modules = {d["module"] for d in data["declarations"]}
            empty_modules = sorted(set(data["modules"]) - emitted_modules)
            rc = 2 if incomplete or empty_modules else 0
            if incomplete:
                print(f"{PROGRAM}: snapshot contains {incomplete} declaration(s) with "
                      "required observations unavailable; inspect the JSON", file=sys.stderr)
            if empty_modules:
                print(f"{PROGRAM}: no declarations to audit in selected module(s): "
                      + ", ".join(empty_modules), file=sys.stderr)
        elif args.command == "compare":
            data = _comparison(args)
            rc = {"pass": 0, "fail": 1, "indeterminate": 2}.get(data.get("result"))
            if rc is None:
                raise InputError("comparison returned an unsupported result")
        else:
            data = _plan(args)
            result = data.get("result")
            complete = data.get("complete")
            if (result, complete) == ("pass", True) and type(complete) is bool:
                rc = 0
            elif (result, complete) == ("indeterminate", False) and type(complete) is bool:
                rc = 2
            else:
                raise InputError("import planner returned an inconsistent completeness result")
        _emit(data, args.output)
        return rc
    except (InputError, OSError, ValueError, subprocess.SubprocessError) as exc:
        print(f"{PROGRAM}: {exc}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print(f"{PROGRAM}: interrupted", file=sys.stderr)
        return 2
    except Exception as exc:
        # An integration or programming error is not a policy violation.
        print(f"{PROGRAM}: internal error ({type(exc).__name__}): {exc}", file=sys.stderr)
        return 2
