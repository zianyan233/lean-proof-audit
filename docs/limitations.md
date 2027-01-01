# Limitations and trust model

LeanProofAudit observes compiled declarations and explicit source import headers.

## Trusted, built modules only

Snapshotting invokes Lean and imports modules from the supplied environment. The exporter does not enable environment-extension initializer execution, but Lean invocation and compiled artifacts still require trust. This program is not a sandbox and must not be used to execute arbitrary untrusted submitted projects, module artifacts or exporter files. It does not disable networking, isolate credentials, enforce container/process permissions, or certify binary provenance.

Use trusted, already-built modules in a controlled, clean environment. For adversarial proof submissions, follow [Lean's official validation guidance](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and use the appropriate isolation and independent checking; do not rely on this CLI alone.

Do not supply credentials as command-line arguments or disclose private artifacts in reports.

## Structural observations, not semantic equivalence

Type/value representations depend on the observed Lean compiler environment, elaboration, private names, universe-parameter naming, imports and implementation details. An exported string change is useful review information but is not necessarily a semantic or source-compatibility break. Equal strings do not prove that the same informal theorem was proved, that every dependency definition is unchanged, that all clients still elaborate, or that the library is correct.

Only observed non-proof declaration values may appear in a snapshot. Missing values and intentionally excluded proof bodies are not checked/proven equivalent. This tool does not compare complete compiled proof terms or replay the kernel. A policy pass is not a theorem proof.

Compare on the same reported Lean version and exporter, with appropriate source/dependency identity. Even the reported release and compiler commit do not establish that two compiler binaries, imported `.olean` artifacts, caches or transitive dependency sources are byte-identical. Pin and verify these independently. The exporter checks selected stored declarations against the merged imported kernel environment and rejects ambiguous inconsistencies rather than exporting a mismatched declaration. This consistency check, and validation of reported inventory counts, do not independently authenticate the artifacts or reconstruct the historical compilation environment of every dependency. Reachable axiom observations describe the actual merged environment.

## Axioms and visibility

Reported axiom sets are derived from a structural traversal of Lean's stored expressions and inherit version-specific behavior. They may include a dependency removed by reduction and are not intended to duplicate every detail of `#print axioms`. They are not independent proof validity and cannot establish correspondence to an informal mathematical statement. In default mode newly reachable disallowed axioms fail the policy; unchanged pre-existing disallowed axioms remain advisory. In particular, a default passing report does not certify the absence of `sorryAx`. The stricter `--strict-axioms` policy rejects all observed disallowed candidate dependencies, but it is not a source scan for `sorry` or a complete proof validity certificate. Allowed axioms are explicit policy assumptions, not validation of an assumption's truth. See the [exporter design notes](exporter-notes.md) for the traversal and metadata scope.

Never interpret missing/unavailable axiom data as an empty set. Visibility and generated/private declaration names are useful structural signals, but Lean module import modes may expose different views. Test intended client import modes independently. A strict comparison detects observed old generated-name losses, not a guarantee that those names constitute stable public API.

## Import planning

The `plan` command builds a reverse graph from explicit source import headers under supplied roots, within supported grammar. It is not a Lean elaborator, Lake workspace resolver, installed module index or runtime import graph. It cannot in general see implicit imports, imports outside supplied roots, dynamically loaded modules, transitive artifact provenance, or all possible downstream consumers.

An incomplete plan means supplied scope was insufficient. Even a complete explicit-source scan is not the complete runtime graph. Use the applicable project dependency tooling and rebuild/test the actual affected client set before acceptance.

## Dependencies, cache, resources and failure

The Python package includes the default Lean exporter source, not a Lean toolchain or compiled library dependencies. The CLI does not automatically build projects, restore Mathlib caches, install toolchains, or fetch missing dependencies. Old artifacts may correspond to different source revisions despite matching module names. Provide a clean pinned build and correct module search paths; absence of error is not a cache-integrity certificate.
The optional `--expect-module-root` guard checks the resolved primary `.olean` location of every selected module using Lean's own search, not the bytes stored in that file. It deliberately does not constrain transitive imports or validate companion artifact locations/content, and it cannot prevent files or directories changing between checks and import. A stable trusted build remains necessary; a guard pass is neither a sandbox nor a proof of the selected checkout's identity.

The opt-in `--record-artifact-manifest` (requiring the bundled exporter and
`--expect-module-root`) records SHA-256 and byte size of selected primary and
present adjacent companion files before and after export. It rejects observed
file/path instability and changed observations, not every possible concurrent
replacement. Adjacent files may be present without being consumed by the
importer. It does not hash the complete transitive import closure or the Lean
executable, authenticate artifact provenance, or check historical compilation
inputs. A different manifest is compatible with a structural comparison pass;
matching manifests do not certify proof validity. Hashing is streaming and
adds I/O, outside the per-subprocess timeout.

Native introspection can consume substantial resources on a large library. A process may fail, be interrupted or encounter unsupported formats. Preserve actual errors and skipped steps; incomplete required evidence is not passing. The CLI applies a finite per-subprocess timeout and capture limits; these are not a process sandbox or memory/disk quota. Input/output JSON is bounded at 64 MiB and captured stderr at 1 MiB. This development release does not promise resume, external attestations or universal compiler/platform support.

## Honest reports

Reports should state target modules, compared snapshots, configured policy, toolchain and skipped/incomplete checks. A compatibility report is not evidence of external adoption, independent proof validation or mathematical novelty.
