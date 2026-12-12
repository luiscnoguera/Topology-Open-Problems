"""Finite rational models only. No graph-limit or topological oracle."""
from fractions import Fraction as F
from itertools import product
import unittest


def fold(x, c, shrink):
    u = x-c
    a = abs(u)
    if a >= 2:
        return x
    v = shrink*a if a <= 1 else shrink+(2-shrink)*(a-1)
    return c + (v if u >= 0 else -v)


class Routing(unittest.TestCase):
    def test_two_pivots(self):
        # Same physical tracks, child anchored midway. Left expands
        # toward t=1 and right contracts from t=0.
        for n in (2, 11, 53):
            for c, p in [(-3, 1), (3, 0)]:
                def slope(t):
                    return 1-abs(t-p)*(1-F(1,n))
                for k in range(-8,9):
                    y = c+F(k,8)
                    parent = fold(y,c,slope(p))
                    marked = fold(parent,c,slope(F(1,2)))
                    for j in range(9):
                        t = F(j,8)
                        self.assertEqual(c+(marked-c)*slope(t)/slope(F(1,2)),
                                         fold(y,c,slope(t)))

    def test_disjoint_union(self):
        grid = [F(k,8) for k in range(-48,49)]
        h = lambda x: fold(x,-3,F(1,5)) if x < 0 else fold(x,3,F(1,7))
        self.assertTrue(all(h(x)<h(y) for x,y in zip(grid,grid[1:])))
        self.assertTrue(all(h(x)==x for x in grid if abs(x)<=1))

    def test_triangle_orientation(self):
        def det(a,b,c):
            return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
        v = [(0,0),(2,0),(2,2),(0,2)]
        for x,y in product(range(-2,11), repeat=2):
            p = F(x,4),F(y,4)
            areas = [det(a,b,p) for a,b in zip(v,v[1:]+v[:1])]
            self.assertEqual(sum(areas),8)
            self.assertEqual(min(areas)>0,0<x<8 and 0<y<8)

    def test_hidden_shear(self):
        # Equal vertices, separated mid-edge. Full boundary detects it.
        for n in range(1,33):
            def wave(x):
                return 2*min(x*n%1,1-x*n%1)
            self.assertTrue(all(wave(F(i,n))==0 for i in range(n+1)))
            self.assertEqual(wave(F(1,2*n)),1)


if __name__ == "__main__":
    unittest.main()
