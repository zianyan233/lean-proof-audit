# v0.1 release checklist

This checklist is not a completed release record. Check items only with actual evidence; record test-output hashes or links as useful.

## Product and scope

- [ ] Confirm narrow compatibility-regression purpose: trusted built modules, structural observations and explicit-source planning only.
- [ ] Confirm version, CLI flags, output schemas and exit codes; align examples with parser.
- [ ] Confirm supported Lean version and Python/platform from clean runs; state untested and deferred scope.
- [ ] Distinguish unavailable required data from empty results, and policy failure from operational failure.
- [ ] Review claims against actual exporter/comparator visibility, private names and missing values/proof bodies.

## Reproducible evidence

- [ ] Run all Python tests from a clean source checkout; record exact command, interpreter version, counts and results.
- [ ] Run actual native Lean fixtures with pinned intended toolchain; record version, commands, selected modules and results (not merely Python exit status).
- [ ] Demonstrate a passing pair and failing/incomplete cases for changed/removed declarations, exact expected-removal matches and stale/unmatched expectations, private strict mode, unavailable/forbidden axioms, default-delta versus strict axiom policy, malformed inputs and different toolchains.
- [ ] Exercise explicit source import resolution, reverse closure, ambiguity/unresolved imports and changed files/modules using small fixtures. State what is not resolved.
- [ ] Check deterministic repeated outputs where intended; inspect JSON and stable ordering.
- [ ] Actually run README instructions or revise as reproducible examples. Mark remaining illustrative examples as such.
- [ ] Independently review integrated source and error paths, including subprocess failure, invalid JSON, missing artifacts and incomplete results.
- [ ] Review and run CI with pinned intended versions, trusted fixture, least repository permissions, no deployment or large library downloads. Skipped native checks are not passes.
- [ ] Verify a clean wheel build includes the single canonical bundled `Export.lean`, LICENSE and NOTICE; install in isolation and test the installed console entry point plus a native snapshot without a source checkout or explicit exporter override. Do not imply the wheel includes Lean or its compiled dependencies.

## Publication review

- [ ] Verify the user-approved standard Apache-2.0 license, copyright 2026 Yuanhongde Wang and NOTICE; preserve third-party obligations if applicable.
- [ ] Confirm consistent package license metadata.
- [ ] Audit tracked files for personal data, credentials, private logs, unexpected binaries, generated outputs and external material.
- [ ] Explain complementary scope relative to existing tools; do not imply affiliation, peer review, funding, community use or endorsement.
- [ ] Tag/release only the exact reviewed revision after actual acceptance and publication authorization; verify public artifacts if/when distributed.
- [ ] Publish a factual changelog with supported operations and limitations.

No fabricated stars, downloads, users, test results or claims of prospective impact belong in release evidence.
