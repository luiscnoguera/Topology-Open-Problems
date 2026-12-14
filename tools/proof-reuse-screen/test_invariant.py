import json
from collections import Counter
from pathlib import Path
import unittest

from invariant import analyse, families, induce, instantiate, term


class InvariantTests(unittest.TestCase):
    def test_repeated_parameter_is_one_and_consistent(self):
        def t(x, y):
            return term(["proof", "common", ["policy", x], ["policy", y]])
        p, holes = induce(t("a", "a"), t("b", "b"))
        self.assertEqual(len(holes), 1)
        self.assertIsNotNone(instantiate(p, t("c", "c")))
        self.assertIsNone(instantiate(p, t("c", "d")))

    def test_two_independent_changes_do_not_pass(self):
        a = term(["proof", "common", ["policy", "a"], ["policy", "b"]])
        b = term(["proof", "common", ["policy", "c"], ["policy", "d"]])
        self.assertEqual(families({"m1": a, "m2": b}, {"policy"}), {})

    def test_reject_blanket_generalization_and_unapproved_slot(self):
        a, b = term(["proof", "one"]), term(["proof", "two"])
        self.assertEqual(families({"m1": a, "m2": b}, {"proof"}), {})
        a = term(["proof", "common", ["domain", "compact"]])
        b = term(["proof", "common", ["domain", "discrete"]])
        self.assertEqual(families({"m1": a, "m2": b}, {"policy"}), {})

    def test_reject_wrong_sort(self):
        with self.assertRaises(ValueError):
            induce(term(["space", "same"]), term(["policy", "same"]))

    def test_fixture_passes_six_and_excludes_wrong_proof_kind(self):
        spec = json.loads(Path(__file__).with_name("invariant-cases.json").read_text())
        resolved = {"m709", "m722", "m716"}
        p = {r["id"]: {"locator": ""} for r in spec["examples"] if r["id"] not in resolved}
        hits, schemas, controls, coverage = analyse(spec, p, resolved, Counter())
        self.assertEqual({x["marginal"] for x in hits}, {"m559","m560","m621","m714","m715","m802"})
        self.assertTrue(all(x["status"] == "conditional_reduction" for x in hits))
        self.assertEqual(len(schemas), 1)
        self.assertEqual(controls[0]["marginal"], "m716")
        self.assertEqual(sum(x["status"] == "typed_no_fit" for x in coverage), 3)

    def test_resolved_target_is_not_double_counted(self):
        spec = json.loads(Path(__file__).with_name("invariant-cases.json").read_text())
        hits, *_ = analyse(spec, {"m559": {"locator": ""}}, {"m709","m722","m559"}, Counter())
        self.assertEqual(hits, [])

    def test_seed_not_in_verified_ledger_cannot_induce(self):
        spec = json.loads(Path(__file__).with_name("invariant-cases.json").read_text())
        hits, schemas, *_ = analyse(spec, {"m559": {"locator": ""}}, {"m709"}, Counter())
        self.assertEqual((hits, schemas), ([], []))


if __name__ == "__main__":
    unittest.main()
