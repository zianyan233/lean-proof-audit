# LeanProofAudit

A local compatibility-regression guard for **trusted, already-built Lean 4 libraries**.

LeanProofAudit compares structural observations of selected compiled declarations and plans affected files from explicit source import headers. It is intended to help maintainers review library refactors, dependency updates and AI-assisted proof changes.

It is **not** a proof checker, sandbox, mathematical-equivalence oracle, or replacement for Lean, Lake, or project-specific CI. A passing comparison means the configured compatibility policy was satisfied for the observed data.

## Status

Version 0.1.0. Local development validation on Linux x86_64, Python 3.12.16 and Lean 4.37.0 (commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) passed **139/139 tests with zero skips**: 118 portable tests and 21 actual native Lean tests. The bundled exporter also passed a warning-as-error elaboration check. Native fixtures exercise declaration kinds and visibility, observed type/value changes, strict/private and axiom policies, exact intentional removals, empty or missing modules, rejection of an ambiguous merged theorem realization, dependency-first compilation, Unicode module-name round-tripping, deterministic repeated export, and selected artifact-manifest identity and fail-closed path checks.

The [CI workflow](https://github.com/zianyan233/lean-proof-audit/actions) runs native Lean fixtures on Linux and separate Windows x64/ARM64 source-planner and portable/mocked tests without loading Lean. The local result above does not establish native Lean snapshot support on Windows or support for arbitrary Lean versions and libraries; check the actual CI result for the revision you use.

## What it is for

| Task | Command | Scope |
|---|---|---|
| Record selected built modules | `snapshot` | Names, declaration kinds, type representations, available non-proof values, reported axioms and visibility |
| Compare before and after | `compare` | Same-toolchain structural changes under a stated policy |
| Plan affected source files | `plan` | Reverse edges in explicit import headers within the supplied source roots |

Typical uses:

- Spot a removed or changed declaration during a proof refactor. Record exact intentional removals with repeatable `--expect-removal NAME` while keeping the rest of the policy strict.
- Review newly reachable axioms and separately reported pre-existing disallowed assumptions; use `--strict-axioms` to reject all disallowed candidate dependencies.
- Record reproducible selected-artifact SHA-256 evidence with `--record-artifact-manifest` and `--expect-module-root` without mistaking it for transitive build authentication.
- Request strict checking of old private/internal declarations, rather than silently ignoring their loss.
- Plan rebuilding explicitly importing source modules, without mistaking the result for the complete runtime dependency graph.

Read the [limitations](docs/limitations.md) before using a report.

## Quick start

Python 3.10 or newer is required. The package contains its default Lean exporter, but snapshotting still requires an actual compatible Lean compiler and trusted modules already built by your project's normal build tooling. This program does not fetch or build their dependencies.

Install from the source checkout (prefer an isolated Python environment):

```sh
python -m pip install .
lean-proof-audit --help
lean-proof-audit --version
```

The Python runtime has no third-party dependencies; building from source requires the packaging tools declared in `pyproject.toml`. An installed local wheel can be used without a separate source checkout or exporter path. Neither the package nor the wheel contains the Lean toolchain or compiled library dependencies.

From the source checkout:

```sh
PYTHONPATH=src python -m leanproofaudit --help
PYTHONPATH=src python -m leanproofaudit --version
```

Try the original, tiny fixtures included in this checkout. They need no Mathlib or third-party Python packages. Set `LEAN` to the actual installed Lean 4.37.0 executable, **not** an elan shim. Run from the project root in a POSIX shell:

```sh
export LEAN=/absolute/path/to/lean
(
  set -eu
  test -x "$LEAN"
  "$LEAN" --version
  repo="$PWD"
  work="$(mktemp -d)"
  export PYTHONPATH="$repo/src"
  export PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1

  for variant in base proof_only type_changed; do
    dir="$work/$variant"
    mkdir "$dir"
    cp "$repo/tests/fixtures/$variant/AuditFixture.lean" "$dir/"
    (
      cd "$dir"
      unset LEAN_PATH LEAN_SYSROOT LEAN_SRC_PATH
      "$LEAN" -o AuditFixture.olean AuditFixture.lean
    )
    python -B -m leanproofaudit snapshot \
      --lean "$LEAN" \
      --cwd "$dir" --lean-path "$dir" --module AuditFixture \
      -o "$work/$variant.json"
  done

  # Expected: exit 0; a proof-body change, not an observed API change.
  python -B -m leanproofaudit compare \
    "$work/base.json" "$work/proof_only.json" \
    --strict-private -o "$work/pass.json"

  # Expected: exit 1; the declaration now takes Int instead of Nat.
  if python -B -m leanproofaudit compare \
    "$work/base.json" "$work/type_changed.json" -o "$work/fail.json"; then
    echo 'Unexpected comparison success' >&2
    exit 1
  else
    test "$?" -eq 1
  fi
  printf 'Reports: %s\n' "$work"
)
```

The build commands above are separate from the snapshot command and compile only the included fixture. They create three isolated snapshots of the identical module name, avoiding accidental cross-checkout artifacts. The corresponding comparison cases are covered by the local native test suite; this shell example is not itself a test receipt. General library paths and optional strict axiom checking are explained in [usage](docs/usage.md).

The installed `lean-proof-audit` command supports the same subcommands and uses the bundled exporter by default, including from outside the source checkout. Supply `--exporter /absolute/path/to/Export.lean` only if you deliberately want to use a different trusted exporter. In either case, pass the actual installed Lean executable and the appropriate compiled-library search paths.

The explicit source-import plan can be used separately:

```sh
PYTHONPATH=src python -m leanproofaudit plan \
  --source-root tests/fixtures/base --changed AuditFixture
```

Output is JSON on standard output unless specified; choose a new file for `-o` (existing paths are refused). A source plan does not build or validate proofs. Unresolved imports may make it incomplete.

The CLI distinguishes success (exit 0), comparison policy failure (exit 1), and incomplete/input/operational failure (exit 2). Do not treat the last two as success. See [usage](docs/usage.md) for a complete local library-review workflow using two trusted built checkouts, one exact toolchain, strict comparison and source-import planning.

## Relationship to existing Lean tools

- [Lean's proof-validation guidance](https://lean-lang.org/doc/reference/latest/ValidatingProofs/), Lake's comparator/checker and `leanchecker`: formal statement, proof and axiom validation.
- [lean-pkg](https://github.com/lean-pkg/lean-pkg): proof-package verification evidence, comparator receipts and registry workflows.
- [lean-action](https://github.com/leanprover/lean-action): GitHub Actions automation for Lean projects.
- [Mathlib](https://github.com/leanprover-community/mathlib4): project-specific build, lint, tests and CI.
- [import-graph](https://github.com/leanprover-community/import-graph): Lean module import graph tooling.

LeanProofAudit focuses on a narrow compatibility diff and explicit source-planning evidence. It complements these tools, does not supersede their validation rules, and is not affiliated with them.

## Development and license

See [contributing](docs/contributing.md) and the [release checklist](docs/release-checklist.md).

Licensed under [Apache-2.0](LICENSE). Copyright 2026 Yuanhongde Wang; see [NOTICE](NOTICE).
