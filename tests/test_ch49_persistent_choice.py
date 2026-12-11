import unittest
from fractions import Fraction as F
from itertools import product


def accepts(x, y, e):
    # Independent feasibility via pairwise slope intervals, both orientations.
    for z in (x, tuple(x[-1]+x[0]-a for a in reversed(x))):
        lo, hi = F(0), None
        for i in range(len(z)):
            for j in range(i+1,len(z)):
                dx, dy = z[j]-z[i], y[j]-y[i]
                lo = max(lo,(dy-2*e)/dx)
                h=(dy+2*e)/dx
                hi=h if hi is None else min(hi,h)
        if lo<hi:
            return True
    return False


def triple(a, scale=F(1)):
    return (F(0),scale*a,scale)


class PersistentChoice(unittest.TestCase):
    def test_alternating(self):
        b=F(1,4); checked=0
        for n in range(24):
            e=F(1,100*2**n); f=e/2; sign=(-1)**n
            # All possible parameters are in the analytic intersection of two
            # open intervals. Sample interior points including the midpoint.
            left=[b+sign*e*F(i,100) for i in range(181,200)]
            right=[b-sign*f*F(i,100) for i in range(181,200)]
            for a in left:
                self.assertTrue(accepts(triple(a),triple(b),e))
                self.assertTrue(accepts(triple(a),triple(b+sign*F(19,5)*e),e))
            for c in right:
                self.assertTrue(accepts(triple(c),triple(b),f))
                self.assertTrue(accepts(triple(c),triple(b-sign*F(19,5)*f),f))
            for a,c in product(left,right):
                self.assertFalse(accepts(triple(a),triple(c),F(11,10)*e))
                self.assertFalse(accepts(triple(c),triple(a),F(11,10)*e))
                checked+=2
        self.assertEqual(checked,17328)

    def test_fixed_truth_unbounded_scale(self):
        b=F(1,4); checked=0
        for i in range(1,41):
            x=triple(b+F(1,100*i),F(i*i))
            self.assertTrue(accepts(x,triple(b),F(1,100*i)))
            for j in (2*i,4*i,8*i,16*i):
                y=triple(b+F(1,100*j),F(j*j))
                # Formula is independent of the scale feasibility routine.
                defect=F(j*j,2)*abs(F(1,100*i)-F(1,100*j))
                self.assertFalse(accepts(x,y,defect))
                self.assertTrue(accepts(x,y,defect+F(1,100000)))
                checked+=2
        self.assertEqual(checked,320)

    def test_common_truth_schedule(self):
        # Direct normalized pair bound, independent interval feasibility.
        b=F(1,4); L=F(3); checked=0
        for n in range(12):
            eta=F(1,2**n); alpha=eta/(8*L)
            for m in range(n,n+8):
                theta=F(1,2**m); beta=theta/(8*L)
                for a,c in product((b-alpha,b+alpha),(b-beta,b+beta)):
                    self.assertTrue(accepts(triple(a,L),triple(b),alpha))
                    self.assertTrue(accepts(triple(c,L),triple(b),beta))
                    self.assertTrue(accepts(triple(a,L),triple(c,L),eta/2))
                    checked+=1
        self.assertEqual(checked,384)

if __name__=='__main__': unittest.main()
