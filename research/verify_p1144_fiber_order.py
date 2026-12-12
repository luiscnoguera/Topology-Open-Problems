"""Finite rational checks of ordered reconstruction; not topology proofs."""
from fractions import Fraction as Q
import unittest


class FiberOrderTests(unittest.TestCase):
    def test_min_max_inverse(self):
        f = lambda x: Q(1,3)*x+2
        g = lambda x: 4*x-1
        fi = lambda z: 3*(z-2)
        gi = lambda z: (z+1)/4
        for i in range(-100,101):
            z=Q(i,10)
            self.assertEqual(min(f(max(fi(z),gi(z))),g(max(fi(z),gi(z)))),z)
            self.assertEqual(max(fi(min(f(z),g(z))),gi(min(f(z),g(z)))),z)

    def test_gate_protects_and_preserves_order(self):
        beta=Q(1,100)
        theta=lambda x:max(0,1-abs(x))
        h=lambda x:x+4*beta*(1-theta(x))
        grid=[Q(i,100) for i in range(-200,201)]
        self.assertTrue(all(h(x)<h(y) for x,y in zip(grid,grid[1:])))
        for x in grid:
            active=x+beta
            inactive=x+4*beta-beta
            self.assertEqual(min(active,inactive),active)

    def test_sorting_displacement(self):
        a=[Q(3),Q(-2),Q(1),Q(0)]
        b=[Q(31,10),Q(-21,10),Q(9,10),Q(1,10)]
        self.assertLessEqual(max(abs(x-y) for x,y in zip(sorted(a),sorted(b))),Q(1,10))

    def test_fixed_rank_interpolation(self):
        anchor=[Q(-1),Q(0),Q(1)]
        time=[Q(-9,10),Q(1,20),Q(21,20)]
        for i in range(2):
            for j in range(101):
                w=Q(j,100)
                x=(1-w)*anchor[i]+w*anchor[i+1]
                y=(1-w)*time[i]+w*time[i+1]
                self.assertLessEqual(abs(y-x),Q(1,10))
                self.assertTrue(time[i]<=y<=time[i+1])

    def test_finite_min_triple(self):
        for x in range(-5,6):
            for y in range(-5,6):
                for z in range(-5,6):
                    self.assertEqual(min(min(x,y),z),min(x,min(y,z)))

    def test_periodic_min_lift(self):
        def phase(s):
            u=s-s//1
            return min(u,1-u)
        f=lambda s:s+phase(s)/4
        g=lambda s:s-phase(s)/3+Q(1,10)
        L=lambda s:min(f(s),g(s))
        grid=[Q(i,200) for i in range(201)]
        self.assertTrue(all(L(x)<L(y) for x,y in zip(grid,grid[1:])))
        self.assertTrue(all(L(x+1)==L(x)+1 for x in grid))
        images=[L(x)-L(x)//1 for x in grid[:-1]]
        self.assertEqual(len(set(images)),len(images))

    def test_incidence_requires_shared_preimage(self):
        C=[{0,1},{1,2}]
        good={0:4,1:5,2:6}
        bad={0:4,1:5,2:4}
        self.assertTrue(all(len({good[x] for x in c})==len(c) for c in C))
        self.assertTrue(all(len({bad[x] for x in c})==len(c) for c in C))
        self.assertEqual({good[x] for x in C[0]} & {good[x] for x in C[1]}, {good[1]})
        self.assertNotEqual({bad[x] for x in C[0]} & {bad[x] for x in C[1]}, {bad[1]})

if __name__=="__main__":
    unittest.main()
