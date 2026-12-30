"""Exact named removal exceptions must not relax other comparison checks."""

import json
from pathlib import Path
import tempfile
import unittest

from leanproofaudit.compare import compare, comparison_exit_code
from leanproofaudit.models import InputError, parse_snapshot
from test_compare import declaration, run_cli, snapshot


class ExpectedRemovalTests(unittest.TestCase):
    def check(self, base, candidate, result, **opts):
        report = compare(base, candidate, **opts)
        self.assertEqual(comparison_exit_code(report), result)
        self.assertEqual(report, compare(parse_snapshot(base), parse_snapshot(candidate), **opts))
        return report

    def test_exact_public_private_and_internal_removals_under_strict_policy(self):
        keep = declaration()
        names = ["Audit.old", "Audit.π", "_private.Audit.0.Audit.secret"]
        base = snapshot(keep, *(declaration(name, visibility=visibility)
                                for name, visibility in zip(names, ("public", "internal", "private"))))
        new = snapshot(keep)
        self.check(base, new, 1, strict_private=True, strict_axioms=True)
        out = self.check(base, new, 0, strict_private=True, strict_axioms=True,
                         expected_removals=list(reversed(names)))
        self.assertEqual(out["policy"]["expected_removals"], sorted(names))
        self.assertEqual(out["counts"]["expected_removed_declarations"], 3)
        self.assertEqual(out["counts"]["unmatched_expected_removals"], 0)
        self.assertEqual(out["counts"]["removed_declarations"], 3)
        rows = out["changes"]
        self.assertEqual([(r["name"], r["category"], r["severity"]) for r in rows],
                         [(name, "expected_declaration_removed", "info") for name in sorted(names)])
        self.assertTrue(all(r["before"]["module"] == "Audit" and r["after"] is None for r in rows))

    def test_stale_unknown_and_new_candidate_name_are_violations(self):
        a = snapshot(declaration())
        b = snapshot(declaration(), declaration("Audit.new"))
        names = ["Audit.f", "Audit.unknown", "Audit.new"]
        out = self.check(a, b, 1, expected_removals=names)
        rows = {r["name"]: r for r in out["changes"]
                if r["category"] == "expected_removal_not_observed"}
        self.assertEqual(set(rows), set(names))
        self.assertTrue(all(r["severity"] == "violation" for r in rows.values()))
        self.assertEqual(rows["Audit.f"]["before"], rows["Audit.f"]["after"])
        self.assertIsNone(rows["Audit.unknown"]["before"])
        self.assertIsNone(rows["Audit.unknown"]["after"])
        self.assertIsNone(rows["Audit.new"]["before"])
        self.assertIsNotNone(rows["Audit.new"]["after"])
        self.assertEqual(out["counts"]["expected_removed_declarations"], 0)
        self.assertEqual(out["counts"]["unmatched_expected_removals"], 3)

    def test_no_prefix_or_glob_matching_and_other_removals_still_fail(self):
        keep = declaration()
        a = snapshot(keep, declaration("Audit.old"), declaration("Audit.old.helper"))
        b = snapshot(keep)
        out = self.check(a, b, 1, expected_removals=["Audit.old"], strict_private=True)
        self.assertIn(("Audit.old.helper", "declaration_removed", "violation"),
                      {(r["name"], r["category"], r["severity"]) for r in out["changes"]})
        for pattern in ("Audit.*", "Audit", "Audit.ol", "audit.old"):
            with self.subTest(pattern=pattern):
                out = self.check(a, b, 1, expected_removals=[pattern])
                self.assertEqual(out["counts"]["expected_removed_declarations"], 0)
                self.assertEqual(out["counts"]["unmatched_expected_removals"], 1)
        # Pattern syntax is not interpreted; names are literal strings.
        a = snapshot(keep, declaration("Audit.«*»"), declaration("Audit.old"))
        b = snapshot(keep, declaration("Audit.old"))
        self.check(a, b, 0, expected_removals=["Audit.«*»"])

    def test_removal_does_not_waive_other_structural_or_axiom_checks(self):
        keep = declaration()
        old = declaration("Audit.old")
        a = snapshot(keep, old)
        opts = dict(expected_removals=["Audit.old"], strict_private=True, strict_axioms=True)
        for candidate, category in (
            (snapshot(declaration(type_repr="Nat")), "type_changed"),
            (snapshot(declaration(visibility="private")), "visibility_changed"),
            (snapshot(declaration(axioms=["sorryAx"])), "new_disallowed_axioms"),
            (snapshot(keep, declaration("Audit.new", visibility="internal",
                                        axioms=["sorryAx"])), "new_disallowed_axioms"),
        ):
            with self.subTest(category=category):
                out = self.check(a, candidate, 1, **opts)
                self.assertIn(category, {r["category"] for r in out["changes"]
                                         if r["severity"] == "violation"})
        a = snapshot(declaration(axioms=["Audit.bad"]), old)
        b = snapshot(declaration(axioms=["Audit.bad"]))
        self.check(a, b, 1, **opts)
        self.check(a, b, 0, expected_removals=["Audit.old"])
        # The exemption cannot silently swallow a changed declaration that
        # is still present under the same name.
        out = self.check(snapshot(keep), snapshot(declaration(type_repr="Nat")), 1,
                         expected_removals=["Audit.f"])
        self.assertEqual({r["category"] for r in out["changes"]},
                         {"expected_removal_not_observed", "type_changed"})

    def test_unavailable_observations_and_incompatible_scopes_are_not_waived(self):
        keep = declaration()
        for changes in ({"axioms": None}, {"visibility": "unknown"}, {"kind": "other"},
                        {"kind": "definition", "value_repr": None}):
            with self.subTest(changes=changes):
                a = snapshot(keep, declaration("Audit.old", **changes))
                out = self.check(a, snapshot(keep), 2, expected_removals=["Audit.old"])
                self.assertEqual(out["counts"]["expected_removed_declarations"], 1)
                self.assertGreater(out["counts"]["indeterminate"], 0)
        a = snapshot(keep, declaration("Audit.old"), metadata={"representation": "fixture-v1"})
        for b in (snapshot(keep), snapshot(keep, metadata={"representation": "fixture-v2"}),
                  snapshot(keep, lean_version="4.37.1", metadata={"representation": "fixture-v1"})):
            with self.subTest(candidate=b):
                out = self.check(a, b, 2, expected_removals=["Audit.old"])
                self.assertFalse(out["comparison_performed"])
                self.assertEqual(out["counts"]["expected_removed_declarations"], 0)
        out = self.check(snapshot(declaration("Audit.old")), snapshot(), 2,
                         expected_removals=["Audit.old"])
        self.assertIn("empty_selected_module", {r["category"] for r in out["changes"]})

    def test_malformed_expectations_are_input_errors(self):
        a = snapshot(declaration())
        for names in ("Audit.f", b"Audit.f", {"Audit.f": "reason"}, None, 42,
                      ["Audit.f", "Audit.f"], [None], [""], [" Audit.f"],
                      ["Audit.f "], ["Audit.\x00"], ["Audit.\ud800"]):
            with self.subTest(names=names), self.assertRaises(InputError):
                compare(a, a, expected_removals=names)

    def test_cli_exact_flags_report_and_exit_status(self):
        keep, old = declaration(), declaration("Audit.old")
        helper = declaration("_private.Audit.0.Audit.old", visibility="private")
        with tempfile.TemporaryDirectory(prefix="leanproofaudit-removal-") as temp:
            a, b = Path(temp) / "before.json", Path(temp) / "after.json"
            a.write_text(json.dumps(snapshot(keep, old, helper)), encoding="utf-8")
            b.write_text(json.dumps(snapshot(keep)), encoding="utf-8")
            opts = ("--strict-private", "--strict-axioms")
            for expected, extra in (
                (1, ()),
                (1, ("--expect-removal", old["name"])),
                (0, ("--expect-removal", helper["name"], "--expect-removal", old["name"])),
                (1, ("--expect-removal", helper["name"], "--expect-removal", old["name"],
                     "--expect-removal", "Audit.never")),
                (2, ("--expect-removal", old["name"], "--expect-removal", old["name"])),
            ):
                with self.subTest(extra=extra):
                    proc = run_cli("compare", a, b, *opts, *extra)
                    self.assertEqual(proc.returncode, expected, (proc.stdout, proc.stderr))
                    if expected != 2:
                        result = json.loads(proc.stdout)
                        self.assertEqual(comparison_exit_code(result), expected)
                        self.assertEqual(result["policy"]["expected_removals"], sorted(extra[1::2]))
                    else:
                        self.assertEqual(proc.stdout, "")
                        self.assertIn("duplicate names", proc.stderr)


if __name__ == "__main__":
    unittest.main()
