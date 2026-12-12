"""Exact finite algebra regressions; not continuum or Lean proofs."""
from fractions import Fraction as F
import unittest

class CocycleSecantTests(unittest.TestCase):
    def test_transition_budget(self):
        for a in range(-5,6):
            for b in range(-5,6):
                self.assertLessEqual(abs(a+b),abs(a)+abs(b))
    def test_quadratic_not_constant_cone(self):
        for n in range(1,30):
            a=F(1,n)
            c=F(1)
            self.assertNotEqual(a*F(1,2)**2,a*c/2)
    def test_midpoint_identity(self):
        for a in range(-5,6):
            for b in range(-5,6):
                self.assertEqual(F(a+b,2)**2-F(b-a,2)**2,a*b)
    def test_whitney_halfway_slope(self):
        for n in range(2,101):
            e=F(1,n)
            self.assertNotEqual(e/2,e*(1-e)/(2-e))
    def test_cutoff_budget(self):
        c=F(1,3)
        for k in range(101):
            t=F(k,100)
            self.assertGreater((1-t)+t*c-F(1,4),0)

if __name__ == "__main__":
    unittest.main()
