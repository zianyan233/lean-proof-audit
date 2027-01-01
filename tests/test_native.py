"""Opt-in actual tiny Lean fixture compilation/export/compare (no Mathlib, no network).

Run with LEANPROOFAUDIT_TEST_LEAN=/absolute/path/to/lean and PYTHONPATH=src.
Without the explicit path this class is skipped in the portable synthetic suite.
CI must set the path and treat missing or invalid compiler as a test failure.
"""
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from test_compare import PROJECT, run_cli

LEAN_ENV = os.environ.get("LEANPROOFAUDIT_TEST_LEAN")

@unittest.skipUnless(LEAN_ENV, "actual Lean test requires LEANPROOFAUDIT_TEST_LEAN")
class NativeFixtureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean = Path(LEAN_ENV)
        if not cls.lean.is_absolute() or not cls.lean.is_file() or not os.access(cls.lean, os.X_OK):
            raise AssertionError("LEANPROOFAUDIT_TEST_LEAN must be an existing absolute executable")
        cls.temp = tempfile.TemporaryDirectory(prefix="leanproofaudit-native-")
        cls.addClassCleanup(cls.temp.cleanup)
        cls.root = Path(cls.temp.name)
        cls.snapshots = {}
        cls.env = os.environ.copy()
        cls.env["LEAN_PATH"] = ""
        cls.env["LEAN_NUM_THREADS"] = "1"
        cls.env["PYTHONDONTWRITEBYTECODE"] = "1"
        cls.env["PATH"] = str(cls.lean.parent) + os.pathsep + cls.env.get("PATH", "")
        cls.version = subprocess.run([str(cls.lean), "--version"], env=cls.env, capture_output=True,
                                     text=True, timeout=20, check=True).stdout
        for fixture in sorted((PROJECT / "tests" / "fixtures").glob("*/AuditFixture.lean")):
            out = cls.root / fixture.parent.name
            out.mkdir()
            shutil.copyfile(fixture, out / "AuditFixture.lean")
            build = subprocess.run([str(cls.lean), "-o", "AuditFixture.olean", "AuditFixture.lean"],
                                   cwd=out, env=cls.env, capture_output=True, text=True, timeout=45)
            if build.returncode:
                raise AssertionError((fixture.name, fixture.parent.name, build.stdout, build.stderr))
            dest = out / "snapshot.json"
            emit = run_cli("snapshot", "--lean", cls.lean,
                           "--module", "AuditFixture", "--cwd", out, "--lean-path", out, "-o", dest)
            if emit.returncode:
                raise AssertionError((fixture.parent.name, emit.stdout, emit.stderr))
            cls.snapshots[fixture.parent.name] = dest
        sizes = sum(p.stat().st_size for p in cls.root.rglob("*") if p.is_file())
        if sizes >= 20 * 1024 * 1024:
            raise AssertionError(f"tiny fixture output exceeds 20 MiB: {sizes}")

    def read(self, name):
        return json.loads(self.snapshots[name].read_text(encoding="utf-8"))

    def compare(self, name, code, *opts):
        p = run_cli("compare", self.snapshots["base"], self.snapshots[name], *opts)
        self.assertEqual(p.returncode, code, (p.stdout, p.stderr))
        return json.loads(p.stdout)

    def test_real_compilation_in_reported_rebuild_batches(self):
        with tempfile.TemporaryDirectory(prefix="leanproofaudit-rebuild-") as tmp:
            src = Path(tmp)
            modules = {
                "ZBase": "def seedValue : Nat := 2\n",
                "LeftPart": "import ZBase\ndef leftVal := seedValue + 1\n",
                "RightPart": "import ZBase\ndef rightVal := seedValue + 2\n",
                "AApp": "import LeftPart\nimport RightPart\nexample : leftVal + rightVal = 7 := rfl\n",
            }
            for name, body in modules.items():
                (src / (name + ".lean")).write_text(body, encoding="utf-8")
            proc = run_cli("plan", "--source-root", src, "--changed", "ZBase", "--rebuild-batches")
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            batches = json.loads(proc.stdout)["rebuild_batches"]
            self.assertEqual(batches, [["ZBase"], ["LeftPart", "RightPart"], ["AApp"]])
            for batch in batches:
                for name in batch:
                    build = subprocess.run([str(self.lean), "-o", name + ".olean", name + ".lean"],
                                           cwd=src, env={**self.env, "LEAN_PATH": str(src)},
                                           capture_output=True, text=True, timeout=45)
                    self.assertEqual(build.returncode, 0, (name, build.stdout, build.stderr))
            self.assertTrue((src / "AApp.olean").is_file())

    def test_real_unicode_module_plan_and_snapshot(self):
        with tempfile.TemporaryDirectory(prefix="leanproofaudit-unicode-") as tmp:
            src = Path(tmp).resolve()
            package = src / "Réseau"
            package.mkdir()
            leaf = package / "Δ₁.lean"
            leaf.write_text("def unicodeAuditValue : Nat := 42\n", encoding="utf-8")
            importer = src / "AuditUser.lean"
            importer.write_text(
                "import Réseau.Δ₁\ntheorem unicodeAuditValue_ok : unicodeAuditValue = 42 := rfl\n",
                encoding="utf-8",
            )
            planned = run_cli("plan", "--source-root", src, "--changed", "Réseau.Δ₁",
                              "--rebuild-batches")
            self.assertEqual(planned.returncode, 0, (planned.stdout, planned.stderr))
            batches = json.loads(planned.stdout)["rebuild_batches"]
            self.assertEqual(batches, [["Réseau.Δ₁"], ["AuditUser"]])
            for batch in batches:
                for name in batch:
                    relative = Path(*name.split("."))
                    build = subprocess.run(
                        [str(self.lean), "-j1", "-DwarningAsError=true", "-o",
                         str(relative.with_suffix(".olean")), str(relative.with_suffix(".lean"))],
                        cwd=src, env={**self.env, "LEAN_PATH": str(src)},
                        capture_output=True, text=True, encoding="utf-8", timeout=45)
                    self.assertEqual(build.returncode, 0, (name, build.stdout, build.stderr))

            # The names in a successful plan are usable as exact snapshot
            # module arguments. Both Unicode package and leaf are real paths.
            options = ["snapshot", "--lean", self.lean, "--cwd", src, "--lean-path", src,
                       "--expect-module-root", src]
            for name in [n for batch in batches for n in batch]:
                options.extend(("--module", name))
            observed = run_cli(*options)
            self.assertEqual(observed.returncode, 0, (observed.stdout, observed.stderr))
            report = json.loads(observed.stdout)
            self.assertEqual(report["modules"], ["AuditUser", "Réseau.Δ₁"])
            self.assertEqual(report["metadata"]["module_declaration_counts"],
                             {"AuditUser": 1, "Réseau.Δ₁": 1})
            self.assertEqual({d["name"]: d["module"] for d in report["declarations"]},
                             {"unicodeAuditValue": "Réseau.Δ₁", "unicodeAuditValue_ok": "AuditUser"})
            self.assertTrue(all(d["axioms"] == [] for d in report["declarations"]))
            self.assertEqual(run_cli(*options).stdout, observed.stdout)

            # Unicode support is not path/escaped-name support, and the
            # native exporter must still reject forbidden filename characters
            # rather than treating these as a missing or empty built module.
            for invalid in ("../Réseau/Δ₁", "Réseau.Δ₁!", "Réseau.Δ₁?",
                            "Réseau.«Δ₁»", "Réseau..Δ₁"):
                with self.subTest(invalid=invalid):
                    rejected = run_cli("snapshot", "--lean", self.lean,
                                       "--cwd", src, "--lean-path", src,
                                       "--expect-module-root", src, "--module", invalid)
                    self.assertEqual(rejected.returncode, 2, (rejected.stdout, rejected.stderr))
                    self.assertEqual(rejected.stdout, "")
                    self.assertIn("module name", rejected.stderr)

    def test_actual_snapshot_target_scope_and_true_version(self):
        data = self.read("base")
        self.assertEqual(data["modules"], ["AuditFixture"])
        match = re.fullmatch(r"Lean \(version ([^,\r\n]+), [^,\r\n]+, commit ([0-9a-f]{7,64}), [^)\r\n]+\)",
                             self.version.strip())
        self.assertIsNotNone(match, self.version)
        self.assertEqual(data["lean_version"], f"{match[1]}+{match[2]}")
        self.assertEqual(data["metadata"]["module_declaration_counts"],
                         {"AuditFixture": len(data["declarations"])})
        names = {d["name"] for d in data["declarations"]}
        self.assertIn("AuditFixture.stable", names)
        self.assertIn("AuditFixture.inc", names)
        self.assertNotIn("Nat.add", names)
        self.assertTrue(all(d["module"] == "AuditFixture" for d in data["declarations"]))

    def test_real_same_api_valid_proof_body_change(self):
        self.compare("proof_only", 0, "--strict-private")
        before = (PROJECT / "tests" / "fixtures" / "base" / "AuditFixture.lean").read_bytes()
        after = (PROJECT / "tests" / "fixtures" / "proof_only" / "AuditFixture.lean").read_bytes()
        self.assertNotEqual(before, after)

    def test_real_type_or_binder_change(self):
        self.compare("type_changed", 1)
        self.compare("binder_changed", 1)

    def test_real_missing_public_and_strict_private(self):
        self.compare("public_removed", 1)
        self.compare("private_removed", 1, "--strict-private")

    def test_real_expected_public_and_private_removals(self):
        wrapper = "AuditFixture.removable"
        options = ("--strict-private", "--strict-axioms", "--expect-removal")
        out = self.compare("public_removed", 0, *options, wrapper)
        self.assertEqual(out["policy"]["expected_removals"], [wrapper])
        self.assertEqual(out["counts"]["expected_removed_declarations"], 1)
        self.assertEqual(out["counts"]["removed_declarations"], 1)
        self.assertIn("expected_declaration_removed", {c["category"] for c in out["changes"]})
        self.compare("base", 1, *options, wrapper)
        # Inspect the real export for the single known private theorem name,
        # not the candidate's arbitrary missing-name set.
        private = [
            d["name"] for d in self.read("base")["declarations"]
            if d["visibility"] == "private" and d["name"].endswith(".AuditFixture.secret")
        ]
        self.assertEqual(len(private), 1)
        out = self.compare("private_removed", 0, *options, private[0])
        self.assertEqual(out["counts"]["removed_declarations"], 1)
        self.assertEqual(out["counts"]["expected_removed_declarations"], 1)
        self.compare("private_removed", 1, *options, wrapper)
        self.compare("public_removed", 1, *options, private[0])

    def test_real_changed_definition_value(self):
        self.compare("value_changed", 1)

    def test_real_reachable_custom_axiom_and_sorry(self):
        self.compare("custom_axiom", 1)
        self.compare("sorry_added", 1)
        for name, suspect in (("custom_axiom", "AuditFixture.bad"), ("sorry_added", "sorryAx")):
            ds = {d["name"]: d for d in self.read(name)["declarations"]}
            self.assertIn(suspect, ds["AuditFixture.trustBoundary"]["axioms"])

    def test_real_preexisting_custom_axiom_is_advisory_not_cleanliness(self):
        path = self.snapshots["custom_axiom"]
        p = run_cli("compare", path, path)
        self.assertEqual(p.returncode, 0, (p.stdout, p.stderr))
        result = json.loads(p.stdout)
        self.assertTrue(any(c["category"] == "preexisting_disallowed_axioms" and
                            c["severity"] == "info" for c in result["changes"]))
        strict = run_cli("compare", path, path, "--strict-axioms")
        self.assertEqual(strict.returncode, 1, (strict.stdout, strict.stderr))
        self.assertEqual(json.loads(strict.stdout)["result"], "fail")

    def test_real_preexisting_sorry_is_advisory_but_strict_never_allows_it(self):
        path = self.snapshots["sorry_added"]
        advisory = run_cli("compare", path, path)
        self.assertEqual(advisory.returncode, 0, (advisory.stdout, advisory.stderr))
        self.assertTrue(any(c["category"] == "preexisting_disallowed_axioms" and
                            c["severity"] == "info" for c in json.loads(advisory.stdout)["changes"]))
        for options in (("--strict-axioms",), ("--strict-axioms", "--allow-axiom", "sorryAx")):
            strict = run_cli("compare", path, path, *options)
            self.assertEqual(strict.returncode, 1, (strict.stdout, strict.stderr))
            self.assertEqual(json.loads(strict.stdout)["result"], "fail")
        self.compare("sorry_added", 1, "--allow-axiom", "sorryAx")

    def test_real_missing_built_module_is_not_an_empty_pass(self):
        root = self.snapshots["base"].parent
        p = run_cli("snapshot", "--lean", self.lean,
                    "--module", "DefinitelyMissingAuditFixture", "--cwd", root,
                    "--lean-path", root)
        self.assertEqual(p.returncode, 2, (p.stdout, p.stderr))

    def test_artifact_manifest_proof_only_build_reproducibility(self):
        reports = {}
        for name in ("base", "proof_only"):
            root = self.snapshots[name].parent
            opts = ("snapshot", "--lean", self.lean, "--cwd", root, "--lean-path", root,
                    "--module", "AuditFixture", "--expect-module-root", ".",
                    "--record-artifact-manifest")
            observed = run_cli(*opts)
            self.assertEqual(observed.returncode, 0, (observed.stdout, observed.stderr))
            self.assertEqual(run_cli(*opts).stdout, observed.stdout)
            report = json.loads(observed.stdout)
            manifest = report["metadata"]["selected_artifact_manifest"]
            for suffix, item in manifest["modules"]["AuditFixture"].items():
                content = (root / f"AuditFixture.{suffix}").read_bytes()
                self.assertEqual(item, {"sha256": hashlib.sha256(content).hexdigest(),
                                        "size_bytes": len(content)})
            reports[name] = report
            (root / "manifest.json").write_text(observed.stdout, encoding="utf-8")
        # Identical structural declarations do not imply identical artifact bytes.
        self.assertEqual(reports["base"]["declarations"], reports["proof_only"]["declarations"])
        self.assertNotEqual(reports["base"]["metadata"]["selected_artifact_manifest"],
                            reports["proof_only"]["metadata"]["selected_artifact_manifest"])
        compared = run_cli("compare", self.snapshots["base"].parent / "manifest.json",
                           self.snapshots["proof_only"].parent / "manifest.json",
                           "--strict-private", "--strict-axioms")
        self.assertEqual(compared.returncode, 0, (compared.stdout, compared.stderr))

    def test_artifact_manifest_module_system_companions_and_shadowed_root(self):
        root = self.root / "manifest-module"
        root.mkdir()
        (root / "ManifestModule.lean").write_text(
            "module\npublic section\ntheorem manifestFixture : True := True.intro\n",
            encoding="utf-8")
        build = subprocess.run(
            [str(self.lean), "-o", "ManifestModule.olean", "ManifestModule.lean"],
            cwd=root, env=self.env, capture_output=True, text=True, timeout=45)
        self.assertEqual(build.returncode, 0, (build.stdout, build.stderr))
        common = ("snapshot", "--lean", self.lean, "--cwd", root, "--module", "ManifestModule",
                  "--expect-module-root", ".")
        observed = run_cli(*common, "--lean-path", root, "--record-artifact-manifest")
        self.assertEqual(observed.returncode, 0, (observed.stdout, observed.stderr))
        parts = json.loads(observed.stdout)["metadata"]["selected_artifact_manifest"]["modules"][
            "ManifestModule"]
        self.assertTrue({"olean", "olean.server", "olean.private"}.issubset(parts))
        for suffix, item in parts.items():
            content = (root / f"ManifestModule.{suffix}").read_bytes()
            self.assertEqual(item, {"sha256": hashlib.sha256(content).hexdigest(),
                                    "size_bytes": len(content)})
        # Wrong-root resolution still fails even with equal bytes in both roots.
        shadow = self.root / "manifest-shadow"
        shadow.mkdir()
        for suffix in parts:
            shutil.copyfile(root / f"ManifestModule.{suffix}", shadow / f"ManifestModule.{suffix}")
        rejected = run_cli(*common, "--lean-path", os.pathsep.join(map(str, (shadow, root))),
                           "--record-artifact-manifest")
        self.assertEqual(rejected.returncode, 2, (rejected.stdout, rejected.stderr))
        self.assertEqual(rejected.stdout, "")
        self.assertIn("selected module ManifestModule resolved to", rejected.stderr)
        # An omitted required module-system facet never becomes clean evidence.
        private = root / "ManifestModule.olean.private"
        private.unlink()
        omitted = run_cli(*common, "--lean-path", root, "--record-artifact-manifest")
        self.assertEqual(omitted.returncode, 2, (omitted.stdout, omitted.stderr))
        self.assertEqual(omitted.stdout, "")

    def test_expected_root_uses_actual_selection_not_cwd(self):
        base = self.snapshots["base"].parent
        other = self.snapshots["type_changed"].parent
        selected = os.pathsep.join(map(str, (other, base)))
        common = ("snapshot", "--lean", self.lean, "--cwd", base,
                  "--module", "AuditFixture", "--lean-path", selected)
        # Both directories hold genuinely built artifacts with distinct types.
        legacy = run_cli(*common)
        self.assertEqual(legacy.returncode, 0, (legacy.stdout, legacy.stderr))
        self.assertEqual(legacy.stdout, self.snapshots["type_changed"].read_text(encoding="utf-8"))
        output = base / "wrong-root.json"
        rejected = run_cli(*common, "--expect-module-root", ".", "-o", output)
        self.assertEqual(rejected.returncode, 2, (rejected.stdout, rejected.stderr))
        self.assertEqual(rejected.stdout, "")
        self.assertIn("selected module AuditFixture resolved to", rejected.stderr)
        self.assertFalse(output.exists())
        accepted = run_cli(*common, "--expect-module-root", "../type_changed")
        self.assertEqual(accepted.returncode, 0, (accepted.stdout, accepted.stderr))
        # Identical v1 JSON: no host path or new comparison metadata.
        self.assertEqual(accepted.stdout, legacy.stdout)

    def test_expected_root_rejects_one_of_multiple_selected_modules(self):
        base = self.snapshots["base"].parent
        package = base / "Nested"
        package.mkdir()
        source = package / "Support.lean"
        source.write_text("def rootGuardNestedFixture : Nat := 42\n", encoding="utf-8")
        compile_result = subprocess.run(
            [str(self.lean), "-DwarningAsError=true", "-o", "Nested/Support.olean",
             "Nested/Support.lean"], cwd=base, env=self.env, capture_output=True,
            text=True, timeout=45)
        self.assertEqual(compile_result.returncode, 0,
                         (compile_result.stdout, compile_result.stderr))
        common = ("snapshot", "--lean", self.lean, "--cwd", base,
                  "--module", "AuditFixture", "--module", "Nested.Support",
                  "--expect-module-root", ".")
        accepted = run_cli(*common, "--lean-path", base)
        self.assertEqual(accepted.returncode, 0, (accepted.stdout, accepted.stderr))
        data = json.loads(accepted.stdout)
        self.assertEqual(data["modules"], ["AuditFixture", "Nested.Support"])
        # A separate same-named package shadows only the second selection.
        shadow = self.root / "nested-shadow"
        (shadow / "Nested").mkdir(parents=True)
        shutil.copyfile(package / "Support.olean", shadow / "Nested/Support.olean")
        rejected = run_cli(*common, "--lean-path", os.pathsep.join(map(str, (shadow, base))))
        self.assertEqual(rejected.returncode, 2, (rejected.stdout, rejected.stderr))
        self.assertEqual(rejected.stdout, "")
        self.assertIn("selected module Nested.Support resolved to", rejected.stderr)

    def test_expected_root_rejects_missing_primary_and_redirected_file(self):
        base = self.snapshots["base"].parent
        root = self.root / "root-guard-redirect"
        root.mkdir()
        # The package exists, but its selected primary artifact does not.
        (root / "Nested").mkdir()
        missing = run_cli("snapshot", "--lean", self.lean, "--cwd", root,
                          "--module", "Nested.Absent", "--lean-path", root,
                          "--expect-module-root", ".")
        self.assertEqual(missing.returncode, 2, (missing.stdout, missing.stderr))
        self.assertEqual(missing.stdout, "")
        self.assertIn("Nested", missing.stderr)
        # CI's native lane is Linux. On platforms with restricted symlink
        # creation, the missing-primary case above still applies.
        if os.name == "posix":
            (root / "AuditFixture.olean").symlink_to(base / "AuditFixture.olean")
            redirected = run_cli("snapshot", "--lean", self.lean, "--cwd", root,
                                 "--module", "AuditFixture", "--lean-path", root,
                                 "--expect-module-root", ".")
            self.assertEqual(redirected.returncode, 2, (redirected.stdout, redirected.stderr))
            self.assertEqual(redirected.stdout, "")
            self.assertIn("not an ordinary primary .olean", redirected.stderr)
            # Explicit root aliases themselves are canonicalized; a nested
            # artifact symlink is not equivalent to selecting a root alias.
            alias = self.root / "root-guard-valid-alias"
            alias.symlink_to(base, target_is_directory=True)
            valid = run_cli("snapshot", "--lean", self.lean, "--cwd", alias,
                            "--module", "AuditFixture", "--lean-path", alias,
                            "--expect-module-root", alias)
            self.assertEqual(valid.returncode, 0, (valid.stdout, valid.stderr))
            self.assertEqual(valid.stdout,
                             self.snapshots["base"].read_text(encoding="utf-8"))

    def test_real_deterministic_repeat_export(self):
        before = self.snapshots["base"].read_bytes()
        root = self.snapshots["base"].parent
        repeat = root / "repeat.json"
        emit = run_cli("snapshot", "--lean", self.lean, "--exporter", PROJECT / "src/leanproofaudit/Export.lean",
                       "--module", "AuditFixture", "--cwd", root, "--lean-path", root, "-o", repeat)
        self.assertEqual(emit.returncode, 0, (emit.stdout, emit.stderr))
        self.assertEqual(before, repeat.read_bytes())


if __name__ == "__main__":
    unittest.main()
