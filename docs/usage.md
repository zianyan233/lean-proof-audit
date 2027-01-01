# Usage (v0.1 interface)

JSON is written to standard output by default (also `-o -`). Use a new path for `-o FILE`; existing files and symlinks are refused. Replace the illustrative paths and module names below with your own trusted library. Check `--help` for actual supported options. Native examples against your library are not acceptance evidence until executed.

## Run from source

```sh
export PYTHONPATH="$PWD/src"
python -m leanproofaudit --help
```

The package exposes `lean-proof-audit` when installed. Running from source avoids installation and fetching build dependencies. Its default exporter lives at `src/leanproofaudit/Export.lean` in the checkout and is included as package data in the wheel; an installed wheel does not require the original source checkout for snapshotting. Pass the actual installed Lean executable (not an elan shim); the pinned native test target is 4.37.0. The package does not include Lean or project dependency artifacts.

## Snapshot

Build your project using its ordinary procedure first. For example, `lake build MyLib.Example` if that is a valid target in your project. Confirm that the compiled files and dependencies belong to the intended checkout and toolchain. The snapshot command does not do those steps for you.

```sh
python -m leanproofaudit snapshot \
  --lean /absolute/path/to/lean \
  --module MyLib.Example --module MyLib.Support \
  --cwd /absolute/path/to/trusted-checkout \
  --lean-path /absolute/path/to/trusted-checkout/.lake/build/lib/lean \
  --expect-module-root .lake/build/lib/lean \
  -o snapshot.json
```

`--lean-path` replaces the inherited `LEAN_PATH`. The CLI also clears inherited `LEAN_SYSROOT` and `LEAN_SRC_PATH`. `--lean` identifies the executable; an optional `--exporter /absolute/path/to/Export.lean` overrides the bundled exporter. Use only an explicitly trusted override, and compare snapshots with a compatible representation and scope. No shell is invoked. The per-subprocess `--timeout` is 120 seconds by default (1–600 seconds). The built modules may require additional compiled search paths. Configure them using the platform's path separator (e.g., a colon on Linux). A same-named module resolved from another directory is not evidence of a build of your intended source.

Optional `--expect-module-root DIR` protects against accidentally selecting a same-named module from the wrong build root. Relative paths are resolved against `--cwd` (or the current directory); the directory must already exist. The bundled exporter checks that Lean's actual selected primary `.olean` path for each requested module has the ordinary, canonical location `DIR/Module/Name.olean` before importing the selected modules. A different path, missing primary file, or redirected primary path causes exit 2 without a snapshot. The option neither adds to nor reorders `--lean-path`; other roots may still supply dependencies. It cannot be used with an explicit `--exporter` override. By itself this option does not change emitted v1 JSON; preserve the invocation and exit status as review evidence. This checks locations, not bytes, private/server/IR companion files, historical build provenance, or transitive dependency identity. Keep the trusted build stable throughout the run; the check does not lock files against concurrent changes.

For optional byte-identity evidence, add `--record-artifact-manifest` to the bundled
exporter and retain `--expect-module-root`:

```sh
lean-proof-audit snapshot --lean /absolute/path/to/lean \
  --cwd /absolute/path/to/trusted-checkout --module MyLib.Example \
  --lean-path /absolute/path/to/trusted-checkout/.lake/build/lib/lean \
  --expect-module-root .lake/build/lib/lean \
  --record-artifact-manifest -o selected-artifacts.json
```

The CLI measures the primary `.olean` and existing adjacent `.olean.server`,
`.olean.private`, `.ir.sig` and `.ir` files under the selected ordinary root.
The optional `metadata.selected_artifact_manifest` stores an algorithm field
(`sha256`) and a map from module names to present file-part names, each with
lowercase `sha256` and `size_bytes`. It records no absolute paths or timestamps.
The primary file must exist; missing required module-system parts still cause
Lean import failure. Redirected or non-regular selected files are rejected.
A changed digest, size, or present-part set between the observations before
and after export causes exit 2 without a snapshot. This adds two streaming
reads of the selected files, so large artifacts increase I/O; the subprocess
timeout does not bound this hashing.

The manifest describes **present adjacent files**, not necessarily every file
consumed by Lean. It does not authenticate a source revision, lock files,
exclude concurrent change-and-revert, cover the compiler or transitive
artifacts, or substitute for kernel/CI checks. The ordinary primary-root
guard still verifies Lean's actual selected path. `compare` deliberately does
not require matching artifact manifests: a valid refactor or proof-only
change can alter bytes without altering the configured structural policy.
The optional evidence does not change default snapshot output or comparison
semantics.

The snapshot schema is `leanproofaudit.snapshot/v1`. Each declaration belongs to one of the selected defining modules, not merely any module transitively imported into their environment. The format records its name, defining module, kind, visibility classification, universe parameters, structural type representation, available non-proof value representation, and reported axiom dependencies. The CLI validates the exporter-reported declaration count for each selected module. If a selected stored declaration is inconsistent with the merged imported kernel environment (for example, an ambiguous compatible theorem realization from another module), the exporter rejects the snapshot instead of assigning the merged observation to the wrong defining module. Reachability still describes the actual merged import environment, not a reconstruction of each dependency's historical compilation context.

- Empty axioms means the exporter reported none; null means unavailable.
- A null value representation is not evidence that a value or proof body is absent or unchanged.
- Visibility may be public, private, internal or unknown. This is a compiler-level classification, not a guarantee of downstream import behavior.

Missing required observations (including unavailable axiom sets or stored definition/opaque values) or a selected module with zero declarations cause exit 2, even if a valid partial snapshot is emitted. Such a snapshot is useful evidence but not complete coverage.

The reported Lean identity includes its release and commit. Preserve the source revision, build identity, actual Lean compiler and snapshot JSON together. The v1 snapshot is not a signed assertion about those inputs.

## Compare

Capture baseline and candidate with the **same Lean version, exporter, and matching selected module scope**. Recorded representation, visibility, axiom, import and proof-body/IR scope metadata must be compatible. A mismatch (including one-sided missing scope metadata) makes comparison indeterminate. Synthetic snapshots without that metadata can test comparison policy; they do not authenticate source or compiled artifacts.

```sh
python -m leanproofaudit compare baseline.json candidate.json -o comparison.json
python -m leanproofaudit compare baseline.json candidate.json \
  --strict-private -o strict-comparison.json
python -m leanproofaudit compare baseline.json candidate.json \
  --strict-private --strict-axioms -o strict-axiom-comparison.json
```

The standard permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. An explicit `--allow-axiom NAME` adds a named allowed assumption when your project deliberately depends on it. Allowing an axiom does not validate that assumption mathematically; `sorryAx` cannot be allowed by this option.

The default policy protects old public declarations from removal or structural changes, including kind, defining module, universe parameters, type, visibility and stored definition/opaque value. Unknown required observations produce an indeterminate result. Private/internal changes are reported but do not by themselves fail the default structural policy; use `--strict-private` to enforce their preservation as well. New declarations are permitted subject to the observation and axiom policy.

When removing a known redundant declaration, keep the rest of the structural policy strict and record the precise exception:

```sh
python -m leanproofaudit compare baseline.json candidate.json \
  --strict-private --strict-axioms --expect-removal MyLib.oldWrapper \
  -o removal-review.json
```

Use the exact name in the baseline snapshot, including any fully qualified private/generated name. Repeat `--expect-removal NAME` for multiple reviewed removals. Each distinct name must exist in the baseline and be absent in the candidate. A name that is still present, never existed in the baseline, or is otherwise unmatched fails the policy; neither prefixes nor wildcard patterns are expanded. Duplicate names are malformed input. The report records `policy.expected_removals`, the observed `expected_declaration_removed` findings, any `expected_removal_not_observed` violations, and separate counts of matched and unmatched expectations. Other removals, changed retained declarations, incomplete observations and all axiom checks still follow the usual policy. An expected removal permits a deliberate compatibility break; it does not show that downstream clients still compile or that a module inventory is complete.

By default the axiom check applies to **newly reachable** dependencies per candidate declaration, including private/internal ones. An already-present disallowed dependency that remains in the same declaration is reported as advisory; even an unchanged pre-existing `sorryAx` is not proof cleanliness. Use `--strict-axioms` to reject every reported disallowed candidate dependency, including pre-existing ones. Adding `sorryAx` is a violation even in default mode and an attempt to allow it is ignored/reported. Unknown required observations remain indeterminate (exit 2), even when the report contains a known violation. Review existing assumptions separately, even on a passing comparison.

Exact structural changes are review signals, not proof of a semantic incompatibility. Inspect new or changed declarations even when a configured policy permits them.

Comparison output `leanproofaudit.compare/v1` reports the policy, counts, sorted changes and result.

| Exit | Meaning |
|---:|---|
| 0 | Configured comparison policy passed on the observed data. |
| 1 | Policy violation detected. |
| 2 | Comparison indeterminate, malformed, incomplete or unable to run. |

Different toolchains or unavailable required data must not be treated as passing. Operational or malformed-input errors may emit an error to standard error with exit 2, without a JSON report.

## Plan

Point the planner at directories corresponding to source module roots. Specify changed module names or source paths:

```sh
python -m leanproofaudit plan \
  --source-root /path/to/project \
  --changed MyLib.Example \
  --changed MyLib/Support.lean -o plan.json
```

Multiple `--source-root` and `--changed` options are supported. Changed paths may be relative to a supplied source root or an exact scanned absolute path; on Windows an absolute path may also use the exact spelling of an explicitly supplied ordinary source root (including a short ancestor spelling) followed by the exact scanned relative suffix, without resolving changed-path descendants, arbitrary aliases or case-folded spellings. Parent-directory components (`..`) are rejected. Module names must match those derived from the source roots.

The `leanproofaudit.plan/v1` output reports source roots, modules, explicit imports and modifiers, changed modules, affected reverse closure (including changes), unresolved external imports, issues, counts, and status/completeness. The scope is explicit source headers: implicit Init and runtime dependencies are not inspected.

Unknown external imports, ambiguous source/module mappings, unsupported headers, unknown changed files or cycles make the plan incomplete (exit 2). The scanner does not follow symlinks during source traversal or changed-path matching; ancestors of selected roots may be canonicalized. It excludes conventional `.git` and `.lake` directories. It handles supported header grammar (`module`, `prelude`, and import declarations including supported `public`, `meta` and `all` modifiers), not arbitrary Lean syntax or bodies. The scanner bounds each header to 2 MiB, 50,000 import entries, and detailed issue reporting to 32 entries plus a summary when capped. See the reported issues and scope before acting on the result.

The `affected` list is alphabetical, **not** a compilation order. Add
`--rebuild-batches` to also emit `rebuild_batches`: each affected module
appears once, after all of its affected explicit imports. Independent modules
in each batch are sorted by name. For instance, if changes to `ZBase` reach
`Left` and `Right`, both imported by `App`, the batches are
`[["ZBase"], ["Left", "Right"], ["App"]]`. Unaffected prerequisites are not
scheduled: build or otherwise provide them first. Any incomplete scan returns
`"rebuild_batches": null` and exit 2, not an executable partial schedule.
Without the flag, the existing JSON is unchanged.

Even complete/pass is relative to this explicit scan, not proof that all runtime dependencies or downstream repositories have been found. Nothing is compiled or kernel-checked by `plan`.

The CI workflow includes a separate, source-only Windows planner job for native x86-64 and ARM64 using Python 3.13.17. It exercises two generated ordinary Lean files, module/relative/absolute changed-path matching, deterministic reverse closure, and exit 2 for an unresolved import. It also runs portable graph, metadata-model, changed-path and synthetic snapshot-comparison regressions, together with mocked snapshot CLI validation and real Python subprocess boundary tests, without loading Lean. The separate symlink probes are skipped only if Windows reports that the required privilege is unavailable; ordinary file checks are not skipped. Check the [CI runs](https://github.com/zianyan233/lean-proof-audit/actions) for actual results; this configuration does not establish native Lean snapshot support on Windows.


## Suggested review sequence

1. Pin and build both checkouts using the ordinary project procedure.
2. Record their identity and use the same exporter/toolchain to snapshot the same module set.
3. Compare policy; review removed names, structural changes, unavailable data and axiom differences.
4. Plan affected explicit source imports, then separately build and test the actual affected dependents.
5. Run applicable official Lean checker and upstream CI requirements. Review the intended mathematical statement independently.
6. Keep source identity, commands and actual outputs. Mark interrupted, skipped and incomplete steps separately; never report these as passes.

### Example: audit a library change before merging

For a library review, use two independently reviewed and already-built local checkouts of the same project. Do not run this on an arbitrary untrusted pull request or artifact. Build each with the same exact, trusted Lean executable and verify its dependency identity through the project's ordinary build process first.

The example below uses the installed CLI, an ordinary project module, and separate report files. Replace the four checkout/search-path examples with your reviewed roots and their complete, checkout-specific compiled-library search paths; append any required built dependency paths explicitly. Do not mix baseline and candidate artifact directories.

```sh
export LEAN=/absolute/path/to/lean
export BASE=/absolute/path/to/trusted-baseline
export NEW=/absolute/path/to/trusted-candidate
export BASE_LEAN_PATH="$BASE/.lake/build/lib/lean"
export NEW_LEAN_PATH="$NEW/.lake/build/lib/lean"
(
  set -eu
  module=MyLib.Example
  reports="$(mktemp -d)"
  "$LEAN" --version
  git -C "$BASE" rev-parse HEAD
  git -C "$NEW" rev-parse HEAD

  lean-proof-audit snapshot --lean "$LEAN" \
    --cwd "$BASE" --lean-path "$BASE_LEAN_PATH" --module "$module" \
    --expect-module-root "$BASE/.lake/build/lib/lean" \
    -o "$reports/baseline.json"
  lean-proof-audit snapshot --lean "$LEAN" \
    --cwd "$NEW" --lean-path "$NEW_LEAN_PATH" --module "$module" \
    --expect-module-root "$NEW/.lake/build/lib/lean" \
    -o "$reports/candidate.json"

  compare_rc=0
  lean-proof-audit compare "$reports/baseline.json" "$reports/candidate.json" \
    --strict-private --strict-axioms -o "$reports/compare.json" || compare_rc=$?

  plan_rc=0
  lean-proof-audit plan --source-root "$NEW" --changed "$module" \
    -o "$reports/plan.json" || plan_rc=$?

  printf 'Reports: %s\nCompare exit: %s; plan exit: %s\n' \
    "$reports" "$compare_rc" "$plan_rc"
  if [ "$compare_rc" -ne 0 ]; then exit "$compare_rc"; fi
  exit "$plan_rc"
)
```

The source root must correspond to Lean module paths; in multi-root projects, supply the relevant roots with repeated `--source-root`. Strict private and axiom checks make a useful conservative gate for some maintainers, but intentional declaration changes still require human review. An incomplete plan is not a complete dependency cone. Review its known affected files and missing scope, then independently rebuild the actual dependents and run the project's checker and CI. Even a passing result is not a proof certificate or an attestation of either Git checkout. This illustrates a local review routine, not a tested integration with any particular external PR or service.
