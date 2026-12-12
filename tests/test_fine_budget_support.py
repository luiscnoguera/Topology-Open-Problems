"""Exact finite sanity tests, not continuum or Lean proofs."""
from fractions import Fraction as F
import unittest


class FineBudgetSupportTests(unittest.TestCase):
    def test_opposite_translation_budget(self):
        for n in (1, 2, 5, 17, 100):
            plus = minus = F(0)
            for k in range(n):
                h = F(1, n)
                d = h * F((-1)**k, 3)
                plus += abs(d-h)
                minus += abs(d+h)
            self.assertGreaterEqual(plus+minus, 2)

    def test_clamp_one_scale(self):
        eps = F(1)
        a = eps/16
        for n in (2, 3, 10, 100):
            def f(t, x):
                return x+a*t*max(-1, min(1, n*x))
            self.assertEqual(f(1,F(1,n))-f(1,-F(1,n)), F(2,n)+2*a)
            self.assertLess(eps/2+2*a, eps)

    def test_relative_radial_interpolation(self):
        R, r0 = F(1), F(3,4)
        for i in range(76,101):
            r = F(i,100)
            for j in range(101):
                t = F(j,100)
                s = (1-t)*R+t*r
                self.assertTrue(r0 <= r <= s <= R)

    def test_finite_label_budget(self):
        e = [F(1,10),F(1,20),F(1,5)]
        x = [F(0)]
        for k, ek in enumerate(e):
            x.append(x[-1]+2*ek*(-1)**k)
        self.assertLessEqual(abs(x[-1]-x[0]),2*sum(e))


if __name__ == "__main__":
    unittest.main()
