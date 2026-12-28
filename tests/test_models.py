"""Strict-schema hostile input unit tests. Synthetic snapshots are NOT compiler evidence."""
import copy
import json
import sys
import unittest
from leanproofaudit.models import InputError, parse_snapshot, parse_snapshot_json

from test_compare import declaration, snapshot


class SnapshotSchemaTests(unittest.TestCase):
    def test_round_trip(self):
        raw = snapshot(declaration(), declaration("Audit.n", kind="definition",
                                                  type_repr="Nat", value_repr="Nat.zero"),
                       metadata={"source": "synthetic test only"})
        parsed = parse_snapshot(raw)
        self.assertEqual(parsed.to_dict(), raw)

    def test_unknowns_are_explicit_data(self):
        raw = snapshot(declaration(visibility="unknown", axioms=None))
        self.assertEqual(parse_snapshot(raw).to_dict()["declarations"][0]["axioms"], None)

    def test_reject_undeclared_module_unsorted_duplicates_or_wrong_kind(self):
        good = snapshot(declaration())
        bad = [
            snapshot(declaration(module="Other")),
            snapshot(declaration(), modules=["Audit", "Audit"]),
            snapshot(declaration(), modules=["Zed", "Audit"]),
            snapshot(declaration(axioms=["propext", "Classical.choice"])),
            snapshot(declaration(axioms=["propext", "propext"])),
            snapshot(declaration(universe_params=["u", "u"])),
            snapshot(declaration(kind="not-a-kind")),
            snapshot(declaration(visibility="secret")),
            snapshot(declaration(type_repr=[])),
            snapshot(declaration(axioms="propext")),
            snapshot(declaration(value_repr=123)),
            snapshot(declaration(name="")),
            snapshot(declaration(), lean_version=""),
            snapshot(declaration(), metadata="verified"),
            snapshot(declaration(), schema="leanproofaudit.snapshot/v999"),
            snapshot(declaration(), unknown_field=True),
        ]
        forged = copy.deepcopy(good)
        forged["declarations"][0]["proof_valid"] = True
        bad.append(forged)
        for raw in bad:
            with self.subTest(raw=raw):
                with self.assertRaises(InputError):
                    parse_snapshot(raw)

    def test_decoder_huge_integer_is_reported_as_input_error(self):
        # CPython 3.11+ limits decimal integer parsing; exercise a bounded
        # over-limit number when that interpreter guard is actually enabled.
        limit = getattr(sys, "get_int_max_str_digits", lambda: 0)()
        if not 0 < limit <= 100_000:
            # On interpreters with no such guard, ordinary JSON numbers work.
            raw = snapshot(declaration(), metadata={"n": 10**100})
            self.assertEqual(parse_snapshot_json(json.dumps(raw)).to_dict(), raw)
            return
        raw = json.dumps(snapshot(declaration(), metadata={"n": "OVERSIZED"}))
        data = raw.replace('"OVERSIZED"', "9" * (limit + 1))
        with self.assertRaises(InputError):
            parse_snapshot_json(data)

    def test_parser_never_silently_defaults_required_fields(self):
        for field in ("schema", "lean_version", "modules", "declarations"):
            raw = snapshot(declaration())
            del raw[field]
            with self.subTest(field=field):
                with self.assertRaises(InputError):
                    parse_snapshot(raw)


if __name__ == "__main__":
    unittest.main()
