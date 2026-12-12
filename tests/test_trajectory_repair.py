"""Exact finite arithmetic regressions, not continuum or Lean proofs."""
from fractions import Fraction as F
import unittest

class TrajectoryRepairTests(unittest.TestCase):
    def test_observation_error(self):
        for a in range(-3,4):
            for b in range(-3,4):
                c,d=a+1,b-1
                self.assertLessEqual(abs(a-b),abs(c-d)+2)
    def test_shear_barrier(self):
        for k in range(-100,101):
            y=F(k,100)
            self.assertGreaterEqual(max(abs(y),abs(y+1)),F(1,2))
    def test_exact_cantor_drift(self):
        for n in range(1,30):
            self.assertEqual(2**(n-1)*2*F(1,2**n),1)
    def test_exterior_margin(self):
        for k in range(1,100):
            D=F(k,100)
            self.assertLess(D/2,1-D/2)
    def test_lifted_middle(self):
        for p in range(-10,11):
            for h in range(-5,6):
                if p>0 or -p<h*h:
                    self.assertGreater(p+h*h,0)
    def test_finite_color_separation(self):
        e=F(1,1000)
        m=5
        k=4
        for i in range(1,m+1):
            for j in range(1,m+1):
                if i==j: continue
                for r in [F(1),F(2,3),F(1,100)]:
                    for t in [r,r*(1+e),r*(1-e)]:
                        self.assertLessEqual(abs(r-t),k*e*(r+t))
                        self.assertGreaterEqual(abs(i*r-j*t),(r+t)/4)
if __name__=="__main__":
    unittest.main()
