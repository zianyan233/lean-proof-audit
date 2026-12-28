"""Policy regression fixtures, independent of the Lean exporter and CLI."""

from dataclasses import replace
import unittest

from leanproofaudit.compare import compare, comparison_exit_code
from leanproofaudit.models import InputError, parse_snapshot


def declaration(name="M.thm", *, module="M", axioms=(), visibility="public"):
    return {
        "name": name,
        "module": module,
        "kind": "theorem",
        "visibility": visibility,
        "universe_params": [],
        "type_repr": "Const True []",
        "value_repr": None,
        "axioms": None if axioms is None else sorted(axioms),
    }


def snapshot(*decls, modules=("M",)):
    return {
        "schema": "leanproofaudit.snapshot/v1",
        "lean_version": "4.37.0",
        "modules": sorted(modules),
        "declarations": sorted(decls, key=lambda d: d["name"]),
    }


class StrictAxiomPolicyTests(unittest.TestCase):
    def check(self, base, new, expected, **options):
        actual = compare(base, new, **options)
        self.assertEqual(comparison_exit_code(actual), expected)
        self.assertEqual(actual, compare(parse_snapshot(base), parse_snapshot(new), **options))
        mode = options.get("strict_axioms", False)
        self.assertIs(actual["policy"]["strict_axioms"], mode)
        self.assertEqual(actual["policy"]["axiom_scope"], (
            "all_reachable_dependencies_per_candidate_declaration" if mode
            else "new_reachable_dependencies_per_candidate_declaration"
        ))
        return {(c["name"], c["category"]): c for c in actual["changes"]}

    def test_unchanged_nonstandard_dependencies_default_advisory_strict_fail(self):
        base = snapshot(declaration(axioms=("User.nonstandard",)))
        for strict, expected, severity in ((False, 0, "info"), (True, 1, "violation")):
            with self.subTest(strict=strict):
                changes = self.check(base, base, expected, strict_axioms=strict)
                row = changes[("M.thm", "preexisting_disallowed_axioms")]
                self.assertEqual(row["severity"], severity)
                self.assertEqual(row["before"], ["User.nonstandard"])
                self.assertEqual(row["after"], ["User.nonstandard"])

    def test_existing_sorry_never_allowed_in_strict_mode(self):
        base = snapshot(declaration(axioms=("sorryAx",)))
        changes = self.check(base, base, 1, strict_axioms=True, allowed_axioms=["sorryAx"])
        self.assertEqual(changes[("M.thm", "preexisting_disallowed_axioms")]["severity"], "violation")
        self.assertEqual(compare(base, base, strict_axioms=True, allowed_axioms=["sorryAx"])
                         ["policy"]["ignored_allowlist_entries"], ["sorryAx"])

    def test_custom_allowlist_extra_and_standard_three(self):
        base = snapshot(declaration(axioms=("Classical.choice", "Quot.sound", "User.ok", "propext")))
        self.check(base, base, 0, strict_axioms=True, allowed_axioms=["User.ok"])
        self.check(base, base, 1, strict_axioms=True)

    def test_new_old_and_removed_dependencies_report_separately(self):
        base = snapshot(declaration(axioms=("User.kept", "User.removed")))
        new = snapshot(declaration(axioms=("User.kept", "User.new")))
        changes = self.check(base, new, 1, strict_axioms=True)
        self.assertEqual(changes[("M.thm", "new_disallowed_axioms")]["after"], ["User.new"])
        self.assertEqual(changes[("M.thm", "preexisting_disallowed_axioms")]["after"], ["User.kept"])
        self.assertEqual(changes[("M.thm", "removed_axioms")]["before"], ["User.removed"])

    def test_strict_axioms_independent_of_private_api_setting(self):
        keep = declaration()
        hidden = declaration("M.private", axioms=("User.hidden",), visibility="private")
        base = snapshot(keep, hidden)
        self.check(base, base, 0)
        self.check(base, base, 1, strict_axioms=True)
        self.check(base, base, 1, strict_axioms=True, strict_private=True)
        self.check(snapshot(keep), base, 1, strict_axioms=True)
        self.check(base, snapshot(keep), 0, strict_axioms=True)

    def test_unknown_baseline_keeps_known_candidate_violation(self):
        base = snapshot(declaration(axioms=None))
        new = snapshot(declaration(axioms=("User.bad",)))
        changes = self.check(base, new, 2, strict_axioms=True)
        self.assertEqual(changes[("M.thm", "axioms_unavailable")]["severity"], "indeterminate")
        violation = changes[("M.thm", "candidate_disallowed_axioms")]
        self.assertEqual(violation["severity"], "violation")
        self.assertIsNone(violation["before"])
        self.assertEqual(violation["after"], ["User.bad"])

    def test_unknown_candidate_does_not_invent_continued_reachability(self):
        base = snapshot(declaration(axioms=("User.bad",)))
        new = snapshot(declaration(axioms=None))
        changes = self.check(base, new, 2, strict_axioms=True)
        self.assertEqual(len(changes), 1)
        self.assertIn(("M.thm", "axioms_unavailable"), changes)

    def test_independent_unknown_dominates_known_candidate_failure(self):
        base = snapshot(declaration(), declaration("M.second", axioms=None))
        new = snapshot(declaration(axioms=("User.bad",)), declaration("M.second", axioms=None))
        changes = self.check(base, new, 2, strict_axioms=True)
        self.assertEqual(changes[("M.thm", "new_disallowed_axioms")]["severity"], "violation")
        self.assertEqual(changes[("M.second", "axioms_unavailable")]["severity"], "indeterminate")

    def test_removed_old_dependency_not_reachable_in_candidate(self):
        original = snapshot(declaration(axioms=("sorryAx",)))
        repaired = snapshot(declaration())
        self.check(original, repaired, 0, strict_axioms=True)

    def test_strict_flag_rejects_non_boolean(self):
        base = snapshot(declaration())
        for invalid in (None, 0, 1, "yes", []):
            with self.subTest(invalid=invalid), self.assertRaises(InputError):
                compare(base, base, strict_axioms=invalid)


class EmptyModuleObservationTests(unittest.TestCase):
    def test_empty_both_snapshots_is_indeterminate(self):
        empty = snapshot()
        for strict in (False, True):
            with self.subTest(strict=strict):
                out = compare(empty, empty, strict_axioms=strict)
                self.assertEqual(comparison_exit_code(out), 2)
                self.assertTrue(out["comparison_performed"])
                self.assertEqual(out["changes"], [{
                    "name": "", "module": "M", "category": "empty_selected_module",
                    "severity": "indeterminate", "before": 0, "after": 0,
                }])

    def test_one_empty_module_among_many_also_blocks(self):
        m = declaration()
        n = declaration("N.thm", module="N")
        full = snapshot(m, n, modules=("M", "N"))
        partial = snapshot(m, modules=("M", "N"))
        for base, candidate, counts in ((full, partial, (1, 0)), (partial, full, (0, 1))):
            with self.subTest(counts=counts):
                out = compare(base, candidate)
                self.assertEqual(comparison_exit_code(out), 2)
                row = next(c for c in out["changes"] if c["category"] == "empty_selected_module")
                self.assertEqual((row["module"], row["before"], row["after"]), ("N", *counts))
                self.assertEqual(len(out["changes"]), 2)  # Also retain known add/remove.

    def test_multiple_empty_modules_have_deterministic_order(self):
        partial = snapshot(declaration(), modules=("M", "N", "A"))
        out = compare(partial, partial)
        self.assertEqual(comparison_exit_code(out), 2)
        self.assertEqual([row["module"] for row in out["changes"]], ["A", "N"])


class SnapshotScopeIdentityTests(unittest.TestCase):
    def test_differing_exporter_semantics_stop_comparison(self):
        for key, a, b in (
            ("representation", "structural/v1", "structural/v2"),
            ("visibility_scope", "exported names", "public API"),
            ("axiom_scope", "types and proofs", "types only"),
            ("import_scope", "full imported data", "public imported data"),
            ("proof_bodies_excluded", True, False),
            ("ir_codegen_extra_constants_included", False, True),
        ):
            with self.subTest(key=key):
                baseline = dict(snapshot(declaration()), metadata={key: a})
                candidate = dict(snapshot(declaration()), metadata={key: b})
                for new, after in ((candidate, b), (snapshot(declaration()), None)):
                    out = compare(baseline, new)
                    self.assertEqual(comparison_exit_code(out), 2)
                    self.assertFalse(out["comparison_performed"])
                    self.assertEqual(out["changes"], [{
                        "name": "", "module": "", "category": "snapshot_scope_mismatch",
                        "severity": "indeterminate", "before": {key: a}, "after": {key: after},
                    }])

    def test_equal_scope_other_metadata_can_change(self):
        base = dict(snapshot(declaration()), metadata={"representation": "structural/v1", "note": "a"})
        new = dict(snapshot(declaration()), metadata={"representation": "structural/v1", "note": "b"})
        out = compare(base, new, strict_axioms=True)
        self.assertEqual(comparison_exit_code(out), 0)
        self.assertTrue(out["comparison_performed"])

    def test_multiple_scope_fields_differ_reported_in_one_row(self):
        base = dict(snapshot(declaration()), metadata={"visibility_scope": "a", "representation": "x"})
        new = dict(snapshot(declaration()), metadata={"visibility_scope": "b", "representation": "y"})
        out = compare(base, new)
        self.assertEqual(comparison_exit_code(out), 2)
        self.assertEqual(out["changes"][0]["before"], {"representation": "x", "visibility_scope": "a"})
        self.assertEqual(out["counts"]["indeterminate"], 1)


class DirectSnapshotValidationTests(unittest.TestCase):
    def test_malformed_dataclasses_cannot_normalize_to_a_pass(self):
        valid = parse_snapshot(snapshot(declaration()))
        row = valid.declarations[0]
        malformed = (
            replace(valid, modules="M"),
            replace(valid, modules=["M"]),
            replace(valid, modules=(1,)),
            replace(valid, declarations=[row]),
            replace(valid, declarations=(declaration(),)),
            replace(valid, declarations=(replace(row, universe_params=""),)),
            replace(valid, declarations=(replace(row, universe_params=[]),)),
            replace(valid, declarations=(replace(row, universe_params=(None,)),)),
            replace(valid, declarations=(replace(row, axioms=""),)),
            replace(valid, declarations=(replace(row, axioms=[]),)),
            replace(valid, declarations=(replace(row, axioms={}),)),
            replace(valid, declarations=(replace(row, axioms=([],)),)),
            replace(valid, declarations=(row, row)),
            replace(valid, metadata=[]),
            replace(valid, metadata={"nested": [object()]}),
        )
        for i, bad in enumerate(malformed):
            for base, candidate in ((valid, bad), (bad, valid)):
                with self.subTest(index=i, candidate_is_bad=candidate is bad), self.assertRaises(InputError):
                    compare(base, candidate, strict_axioms=True)

    def test_cyclic_direct_metadata_is_input_error_not_unbounded_recursion(self):
        valid = parse_snapshot(snapshot(declaration()))
        metadata = {}
        metadata["cycle"] = metadata
        with self.assertRaises(InputError):
            compare(valid, replace(valid, metadata=metadata))

    def test_good_dataclass_matches_validated_json(self):
        raw = snapshot(declaration(axioms=("Classical.choice",)))
        valid = parse_snapshot(raw)
        self.assertEqual(compare(valid, valid, strict_axioms=True), compare(raw, raw, strict_axioms=True))
        self.assertEqual(comparison_exit_code(compare(valid, valid, strict_axioms=True)), 0)


class ExporterMetadataAndGeneratedDependencyTests(unittest.TestCase):
    @staticmethod
    def exported(*decls, counts=None, modules=("M",)):
        result = snapshot(*decls, modules=modules)
        result["lean_version"] = "4.37.0+abcdef0123456789"
        result["metadata"] = {
            "commit": "abcdef0123456789",
            "release_version": "4.37.0",
            "module_declaration_counts": (
                {m: sum(d["module"] == m for d in decls) for m in modules}
                if counts is None else counts
            ),
            "representation": "leanproofaudit.expr/v1 (structural JSON string; metadata stripped)",
            "visibility_scope": "Exported olean membership with private/internal name conventions; not an API stability guarantee.",
            "axiom_scope": "Reachable kernel constants through types, stored values including proofs, inductive/constructor families and recursor rules. Missing or open dependencies yield null.",
            "import_scope": "Full private data of trusted pre-built modules; loadExts=false; no source build.",
            "proof_bodies_excluded": True,
            "ir_codegen_extra_constants_included": False,
        }
        return result

    def test_matching_observation_scope_with_valid_different_counts(self):
        base = self.exported(declaration())
        new = self.exported(declaration(), declaration("M.new"))
        out = compare(base, new, strict_axioms=True)
        self.assertEqual(comparison_exit_code(out), 0)
        self.assertEqual(out["counts"]["added_declarations"], 1)

    def test_module_counts_malformed_and_empty_forgery_fail_closed(self):
        base = self.exported(declaration())
        for counts in ({}, {"M": 0}, {"M": 2}, {"M": True}, {"M": 1, "N": 0}):
            with self.subTest(counts=counts), self.assertRaises(InputError):
                compare(base, self.exported(declaration(), counts=counts))
        # An internally consistent zero count still does not show coverage.
        empty = self.exported(counts={"M": 0})
        out = compare(empty, empty, strict_axioms=True)
        self.assertEqual(comparison_exit_code(out), 2)
        self.assertEqual(out["changes"][0]["category"], "empty_selected_module")

    def test_new_generated_private_and_internal_axioms_are_not_exempt(self):
        base = self.exported(declaration())
        for visibility in ("private", "internal"):
            generated = declaration("_private.M.0.M._match_1", axioms=("sorryAx",), visibility=visibility)
            for strict_axioms in (False, True):
                with self.subTest(visibility=visibility, strict_axioms=strict_axioms):
                    new = self.exported(declaration(), generated)
                    out = compare(base, new, strict_axioms=strict_axioms, allowed_axioms=["sorryAx"])
                    self.assertEqual(comparison_exit_code(out), 1)
                    self.assertTrue(any(c["name"] == generated["name"] and c["severity"] == "violation"
                                        for c in out["changes"]))

    def test_known_generated_failure_and_unknown_visibility_both_reported(self):
        base = self.exported(declaration())
        new = self.exported(
            declaration(),
            declaration("M.generated", visibility="internal", axioms=("sorryAx",)),
            declaration("M.unknown", visibility="unknown"),
        )
        out = compare(base, new, strict_axioms=True)
        self.assertEqual(comparison_exit_code(out), 2)
        categories = {(row["name"], row["category"]) for row in out["changes"]}
        self.assertIn(("M.generated", "new_disallowed_axioms"), categories)
        self.assertIn(("M.unknown", "visibility_unavailable"), categories)


if __name__ == "__main__":
    unittest.main()
