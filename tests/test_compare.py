"""Hostile comparators: generated synthetic snapshots test policy, not Lean proof validity."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

PROJECT = Path(__file__).resolve().parents[1]


def declaration(name="Audit.f", **changes):
    d = {
        "name": name,
        "module": "Audit",
        "kind": "theorem",
        "visibility": "public",
        "universe_params": [],
        "type_repr": "forall (n : Nat), Eq n n",
        "value_repr": None,
        "axioms": [],
    }
    d.update(changes)
    return d


def snapshot(*decls, **changes):
    s = {
        "schema": "leanproofaudit.snapshot/v1",
        "lean_version": "4.37.0",
        "modules": ["Audit"],
        "declarations": sorted(decls, key=lambda d: d["name"]),
    }
    s.update(changes)
    return s


def run_cli(*args):
    env = os.environ.copy()
    env["PYTHONPATH"] = str(PROJECT / "src")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    env["LEAN_NUM_THREADS"] = "1"
    return subprocess.run(
        [sys.executable, "-B", "-m", "leanproofaudit", *map(str, args)],
        cwd=PROJECT, env=env, capture_output=True, text=True, encoding="utf-8", timeout=30,
    )


class ComparePolicyTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-compare-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def compare(self, baseline, candidate, code, *opts):
        before, after = self.root / "before.json", self.root / "after.json"
        before.write_text(json.dumps(baseline), encoding="utf-8")
        after.write_text(json.dumps(candidate), encoding="utf-8")
        proc = run_cli("compare", before, after, *opts)
        self.assertEqual(proc.returncode, code, (proc.stdout, proc.stderr))
        if proc.stdout.strip():
            result = json.loads(proc.stdout)
            self.assertEqual(result["schema"], "leanproofaudit.compare/v1")
            self.assertEqual(result["result"], {0: "pass", 1: "fail", 2: "indeterminate"}[code])
            self.assertIsInstance(result["changes"], list)
            self.assertEqual(result["changes"], sorted(result["changes"], key=lambda c: (
                c["name"], c["category"], c["module"])))
            return result
        self.assertEqual(code, 2, proc.stderr)
        return None

    def test_equal_observed_theorem_snapshot_is_pass_not_proof_claim(self):
        a = snapshot(declaration())
        result = self.compare(a, a, 0)
        self.assertEqual(result["changes"], [])
        self.assertNotIn("valid_proof", result)
        self.assertNotIn("semantic_equivalence", result)

    def test_changed_type_and_explicit_binder_are_failures(self):
        base = snapshot(declaration())
        for changed in ("forall (n : Int), Eq n n", "forall {n : Nat}, Eq n n"):
            with self.subTest(changed=changed):
                out = self.compare(base, snapshot(declaration(type_repr=changed)), 1)
                self.assertTrue(any(c["name"] == "Audit.f" and c["severity"] == "violation"
                                    for c in out["changes"]))

    def test_changed_universe_order_or_kind_fails(self):
        base = snapshot(declaration(universe_params=["u", "v"]))
        self.compare(base, snapshot(declaration(universe_params=["v", "u"])), 1)
        self.compare(snapshot(declaration()),
                     snapshot(declaration(kind="axiom")), 1)

    def test_removed_public_fails_private_only_strict_fails(self):
        public = declaration()
        private = declaration("Audit._private.helper", visibility="private")
        base = snapshot(public, private)
        self.compare(base, snapshot(private), 1)
        result = self.compare(base, snapshot(public), 0)
        self.assertTrue(any(c["name"] == private["name"] for c in result["changes"]))
        self.compare(base, snapshot(public), 1, "--strict-private")

    def test_reduced_visibility_fails(self):
        self.compare(snapshot(declaration()), snapshot(declaration(visibility="private")), 1)

    def test_same_definition_value_pass_changed_value_fail(self):
        defn = declaration(kind="definition", type_repr="Nat", value_repr="Nat.succ 1")
        base = snapshot(defn)
        self.compare(base, base, 0)
        changed = copy.deepcopy(defn)
        changed["value_repr"] = "Nat.succ 2"
        self.compare(base, snapshot(changed), 1)

    def test_missing_definition_or_opaque_value_is_indeterminate(self):
        for kind in ("definition", "opaque"):
            with self.subTest(kind=kind):
                a = snapshot(declaration(kind=kind, type_repr="Nat", value_repr=None))
                b = snapshot(declaration(kind=kind, type_repr="Nat", value_repr="Nat.zero"))
                # A null observation does not show unchanged code.
                self.compare(a, a, 2)
                self.compare(a, b, 2)

    def test_new_reachable_nonstandard_axiom_and_sorry_fail(self):
        base = snapshot(declaration())
        for ax in ("sorryAx", "Audit.customAxiom", "Lean.ofReduceBool"):
            with self.subTest(axiom=ax):
                result = self.compare(base, snapshot(declaration(axioms=[ax])), 1)
                self.assertTrue(any(c["name"] == "Audit.f" and c["severity"] == "violation"
                                    for c in result["changes"]))

    def test_new_foundational_axioms_allowlist(self):
        a = snapshot(declaration())
        b = snapshot(declaration(axioms=["Classical.choice", "Quot.sound", "propext"]))
        self.compare(a, b, 0)

    def test_explicit_allowlist_is_not_default(self):
        a = snapshot(declaration())
        b = snapshot(declaration(axioms=["Audit.allowed"]))
        self.compare(a, b, 1)
        self.compare(a, b, 0, "--allow-axiom", "Audit.allowed")

    def test_sorry_is_not_overridable_by_custom_allowlist(self):
        a = snapshot(declaration())
        b = snapshot(declaration(axioms=["sorryAx"]))
        # An explicit forbidden allowance cannot hide a new sorry dependency.
        result = self.compare(a, b, 1, "--allow-axiom", "sorryAx")
        self.assertIn("sorryAx", result["policy"]["ignored_allowlist_entries"])
        # The direct API also never allows the new sorry dependency.
        from leanproofaudit.compare import compare
        self.assertEqual(compare(a, b, allowed_axioms=["sorryAx"])["result"], "fail")

    def test_preexisting_nofoundation_axiom_advisory_not_global_cleanliness(self):
        a = snapshot(declaration(axioms=["Audit.preexisting"]))
        result = self.compare(a, a, 0)
        self.assertTrue(any(c["category"] == "preexisting_disallowed_axioms" and
                            c["severity"] == "info" for c in result["changes"]))
        strict = self.compare(a, a, 1, "--strict-axioms")
        self.assertTrue(any(c["category"] == "preexisting_disallowed_axioms" and
                            c["severity"] == "violation" for c in strict["changes"]))

    def test_strict_axioms_reject_existing_sorry_unknown_stays_indeterminate(self):
        with_sorry = snapshot(declaration(axioms=["sorryAx"]))
        self.compare(with_sorry, with_sorry, 0)
        self.compare(with_sorry, with_sorry, 1, "--strict-axioms", "--allow-axiom", "sorryAx")
        unknown = snapshot(declaration(axioms=None))
        self.compare(unknown, unknown, 2, "--strict-axioms")

    def test_unknown_dominates_an_independent_policy_violation(self):
        a = snapshot(declaration(), declaration("Audit.g"))
        b = snapshot(declaration(type_repr="Nat"), declaration("Audit.g", axioms=None))
        self.compare(a, b, 2)

    def test_new_public_theorem_allowed_but_its_axiom_still_checked(self):
        a = snapshot(declaration())
        self.compare(a, snapshot(declaration(), declaration("Audit.new")), 0)
        self.compare(a, snapshot(declaration(),
                                 declaration("Audit.new", axioms=["Audit.hidden"])), 1)

    def test_unknown_axioms_on_equal_snapshot_not_no_axioms(self):
        a = snapshot(declaration(axioms=None))
        self.compare(a, a, 2)
        self.compare(snapshot(declaration()), a, 2)

    def test_unknown_visibility_is_indeterminate(self):
        a = snapshot(declaration(visibility="unknown"))
        self.compare(a, a, 2)
        self.compare(snapshot(declaration()), a, 2)

    def test_different_toolchain_or_module_selection_indeterminate(self):
        a = snapshot(declaration())
        self.compare(a, snapshot(declaration(), lean_version="4.37.1"), 2)
        self.compare(a, snapshot(modules=["Other"]), 2)

    def test_empty_selected_module_is_indeterminate(self):
        # No captured declarations can mean a truncated or omitted module; never certify it.
        a = snapshot()
        self.compare(a, a, 2)

    def test_module_count_mismatch_rejected(self):
        a = snapshot(declaration())
        forged = snapshot(declaration(), metadata={"module_declaration_counts": {"Audit": 2}})
        self.compare(a, forged, 2)

    def test_incomplete_or_forged_snapshot_metadata_cannot_pass(self):
        a = snapshot(declaration())
        b = snapshot(declaration(axioms=None), metadata={"verified": True, "all_standard": True})
        self.compare(a, b, 2)

    def test_duplicate_declarations_unsorted_or_missing_fields_not_pass(self):
        a = snapshot(declaration())
        b = snapshot(declaration(), declaration())
        self.compare(a, b, 2)
        b = snapshot(declarations=[declaration("Audit.z"), declaration("Audit.a")])
        self.compare(a, b, 2)
        for field in ("kind", "type_repr", "axioms", "value_repr", "universe_params", "module"):
            with self.subTest(missing=field):
                b = copy.deepcopy(a)
                del b["declarations"][0][field]
                self.compare(a, b, 2)

    def test_duplicate_json_keys_invalid_json_and_nonfinite_data_fail_closed(self):
        before, after = self.root / "before.json", self.root / "after.json"
        raw = json.dumps(snapshot(declaration()))
        before.write_text(raw, encoding="utf-8")
        for bad in (
            raw.replace('"modules":', '"modules": ["Other"], "modules":', 1),
            raw.replace('"value_repr": null', '"value_repr": NaN', 1),
            "{",
        ):
            with self.subTest(bad=bad[:35]):
                after.write_text(bad, encoding="utf-8")
                p = run_cli("compare", before, after)
                self.assertEqual(p.returncode, 2, (p.stdout, p.stderr))

    def test_missing_input_and_not_a_snapshot_exit_two(self):
        before, after = self.root / "before.json", self.root / "after.json"
        before.write_text(json.dumps(snapshot(declaration())), encoding="utf-8")
        self.assertEqual(run_cli("compare", before, after).returncode, 2)
        after.write_text('{"schema":"leanproofaudit.plan/v1"}', encoding="utf-8")
        self.assertEqual(run_cli("compare", before, after).returncode, 2)

    def test_output_no_clobber_existing_file(self):
        a = snapshot(declaration())
        self.compare(a, a, 0)
        victim = self.root / "before.json"
        original = victim.read_bytes()
        args = ["compare", victim, self.root / "after.json", "-o"]
        p = run_cli(*args, victim)
        self.assertEqual(p.returncode, 2, (p.stdout, p.stderr))
        self.assertEqual(victim.read_bytes(), original)

    def make_symlink(self, link, target):
        try:
            link.symlink_to(target)
        except OSError as exc:
            # Only the documented missing Windows privilege (1314) is an
            # optional test capability. Every other error, including POSIX
            # failures, must remain a real test failure.
            if os.name == "nt" and getattr(exc, "winerror", None) == 1314:
                self.skipTest("Windows symlink privilege unavailable: WinError 1314")
            raise

    def test_output_no_clobber_existing_symlink(self):
        a = snapshot(declaration())
        self.compare(a, a, 0)
        victim = self.root / "before.json"
        original = victim.read_bytes()
        args = ["compare", victim, self.root / "after.json", "-o"]
        link = self.root / "link.json"
        self.make_symlink(link, victim)
        p = run_cli(*args, link)
        self.assertEqual(p.returncode, 2, (p.stdout, p.stderr))
        self.assertTrue(link.is_symlink())
        self.assertEqual(victim.read_bytes(), original)

    def test_output_no_clobber_dangling_symlink(self):
        a = snapshot(declaration())
        self.compare(a, a, 0)
        args = ["compare", self.root / "before.json", self.root / "after.json", "-o"]
        dangling = self.root / "dangling"
        self.make_symlink(dangling, self.root / "never-created.json")
        p = run_cli(*args, dangling)
        self.assertEqual(p.returncode, 2)
        self.assertTrue(dangling.is_symlink())
        self.assertFalse((self.root / "never-created.json").exists())

    def test_deterministic_report_and_file_output(self):
        a = snapshot(declaration())
        b = snapshot(declaration(type_repr="Nat"), declaration("Audit.new"))
        one = self.compare(a, b, 1)
        two = self.compare(a, b, 1)
        self.assertEqual(one, two)
        path = self.root / "report.json"
        p = run_cli("compare", self.root / "before.json", self.root / "after.json", "-o", path)
        self.assertEqual(p.returncode, 1, (p.stdout, p.stderr))
        self.assertEqual(json.loads(path.read_text(encoding="utf-8")), one)


if __name__ == "__main__":
    unittest.main()
