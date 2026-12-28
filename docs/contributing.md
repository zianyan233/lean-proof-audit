# Contributing

The project aims to be useful and small: compatibility-regression evidence for trusted Lean 4 libraries. Prefer a reproducible minimal problem and precise fix over broad feature lists.

## Scope

Suitable improvements include declaration-snapshot fidelity, fail-closed comparison policy, explicit import-planner completeness, CLI behavior, focused regression tests and portability backed by actual runs.

Out of scope for this version: replacing Lean's kernel, hosting proof submissions, executing untrusted projects, publishing proof certificates, replicating a generic receipt registry, fetching large libraries by default, and claiming semantic equivalence or full runtime reverse-dependency coverage.

Keep changes focused. Preserve upstream copyrights/licenses where applicable. Do not incorporate third-party code without following its license, private campaign material, validation logs or secrets.

## Tests

From the checkout, run the Python suite:

```sh
PYTHONPATH=src PYTHONDONTWRITEBYTECODE=1 \
  python -B -m unittest discover -s tests -v
```

The native Lean integration suite uses small trusted fixtures and is explicitly opted in:

```sh
LEANPROOFAUDIT_TEST_LEAN=/absolute/path/to/lean \
  PYTHONPATH=src PYTHONDONTWRITEBYTECODE=1 \
  python -B -m unittest discover -s tests -p 'test_native*.py' -v
```

The local complete suite passed 91/91 on Linux x86_64, Python 3.12.16 and Lean 4.37.0 (78 portable tests, 13 actual native tests, zero skips). Without the explicit environment variable the native tests are skipped. A Python-only result is not evidence that the exporter worked; verify that the native test really ran. A failed, skipped or interrupted native test cannot be reported as passing.

Tests should cover a passing case and the relevant changed, missing, unknown or incomplete case. For exporter changes, construct small examples that compile with the supported Lean toolchain alone. Avoid Mathlib downloads or network access for fixture tests.

## Review checklist

- State behavior, compiler versions and a minimal reproducer.
- Demonstrate an actual baseline failure or concrete limitation, and regression test if applicable.
- Run relevant Python and native tests, recording exact commands/results and what did not run.
- Review schema, exit codes, trust boundaries, visibility and policy handling carefully.
- Update documentation when behavior changes; keep examples aligned with the parser.
- Be clear about AI-assisted work and independently review/test it. Do not supply fabricated logs, benchmarks, usage counts or endorsements.

The included CI workflow is configured for Python 3.12.12 and the exact official Lean 4.37.0 release, checked against the pinned distribution hash. It uses small repository fixtures, read-only repository permissions, no repository secrets, no Mathlib fetch, and no deployment steps. Public execution is not yet verified. The initial metadata supports Python 3.10+, but the single CI combination does not establish compatibility with all Python or Lean versions. CI success does not validate every actual library.

See the [release checklist](release-checklist.md). The project uses Apache-2.0; follow [LICENSE](../LICENSE) and preserve [NOTICE](../NOTICE).
