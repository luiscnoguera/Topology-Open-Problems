import unittest
from fractions import Fraction


def increasing_accepts(x, y, e):
    # Integer coordinates and tolerance in the same units.
    # Each pair bounds the admissible slope; no residual minimizer is used.
    lo, hi = (0, 1), None
    for j in range(len(x)):
        for i in range(j+1, len(x)):
            dx, dy = x[i]-x[j], y[i]-y[j]
            p, q = (dy-2*e, dx), (dy+2*e, dx)
            if p[0]*lo[1] > lo[0]*p[1]:
                lo = p
            if hi is None or q[0]*hi[1] < hi[0]*q[1]:
                hi = q
    return lo[0]*hi[1] < hi[0]*lo[1]


def accepts(x, y, e):
    return increasing_accepts(x, y, e) or increasing_accepts(tuple(x[-1]-a for a in reversed(x)), y, e)


class ShapeObstructions(unittest.TestCase):
    def test_three_candidates(self):
        ys = [(0, 100, 200, 1000), (0, 138, 200, 1000), (0, 138, 238, 1000)]
        e = 10
        for i in range(3):
            for j in range(i+1, 3):
                x = tuple((a+b)//2 for a,b in zip(ys[i],ys[j]))
                self.assertTrue(accepts(x, ys[i], e))
                self.assertTrue(accepts(x, ys[j], e))
        # Necessary middle-point constraints force u,v into these bands
        # in one common orientation. Check all grid points therein.
        count = 0
        for u in range(1, 1000):
            for v in range(u+1, 1000):
                # Both orientations checked, even if the point lies outside the bands.
                if accepts((0,u,v,1000), ys[0], e) and accepts((0,u,v,1000), ys[1], e):
                    count += 1
                    self.assertFalse(accepts((0,u,v,1000), ys[2], e))
        self.assertGreater(count, 0)
        print('pair accepted grid outputs:', count, 'of', 999*998//2)

    def test_triples_independent_formula(self):
        n = 0
        for a in range(1,51):
            for b in range(1,51):
                for e in (1,2,5,10):
                    self.assertEqual(accepts((0,a,100),(0,b,100),e), abs(a-b)<2*e)
                    n += 1
        print('triple comparisons:',n)

    def test_strict_margin(self):
        for n in range(1, 101):
            a = Fraction(3,10)-Fraction(1,200*n)
            b = Fraction(2,5)-Fraction(1,100*n)
            self.assertLess(abs(a-Fraction(1,5)), Fraction(1,10))
            self.assertLess(abs(a-b), Fraction(1,10))
        self.assertEqual(abs(Fraction(3,10)-Fraction(1,5)),Fraction(1,10))

if __name__ == '__main__':
    unittest.main()
