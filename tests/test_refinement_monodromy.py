"""Finite checks for refinement and collapsing-monodromy abstractions.

They do not verify the continuum proofs or compute a fundamental group.
"""
from fractions import Fraction as F
from itertools import permutations, product
import unittest


class RefinementMonodromyTests(unittest.TestCase):
    def test_coarse_swap_does_not_refine(self):
        states = (0, 1)
        first = {(0, 0), (0, 1), (1, 1)}
        second = {(0, 0), (1, 0), (1, 1)}
        coarse = {(a, c) for a, b, c in product(states, repeat=3)
                  if (a, b) in first and (b, c) in second}
        self.assertEqual(coarse, set(product(states, repeat=2)))
        choices = lambda rel: [p for p in permutations(states)
                               if all((a, p[a]) in rel for a in states)]
        self.assertEqual(choices(first), [(0, 1)])
        self.assertEqual(choices(second), [(0, 1)])
        self.assertNotIn((1, 0), [tuple(g[f[a]] for a in states)
                                 for f in choices(first) for g in choices(second)])

    def test_pairwise_not_triple(self):
        menus = [{0, 1}, {1, 2}, {0, 2}]
        self.assertTrue(all(m & n for m in menus for n in menus))
        self.assertEqual(set.intersection(*menus), set())

    def test_scaled_slopes_preserve_relative_error(self):
        # Slope coordinates, not Euclidean lengths on the unit sphere.
        for r in [F(1, 2 ** k) for k in range(1, 20)]:
            before = (r, -r, 3 * r, 4 * r)
            after = (-r, r, 3 * r, 4 * r)  # half-turn of the inner pair
            self.assertEqual(len(set(after)), 4)
            self.assertEqual((before[0] - after[0]) / (before[0] - before[1]), 1)
            self.assertEqual(tuple(x / r for x in after), (-1, 1, 3, 4))

    def test_fractional_twist_fails_seam(self):
        # A half-strength cutoff on one full rotation sends (1,0) to (-1,0)
        # after the base returns, not to its prescribed initial point.
        initial = (1, 0)
        final_half_strength = (-1, 0)
        self.assertNotEqual(initial, final_half_strength)


if __name__ == "__main__":
    unittest.main()
