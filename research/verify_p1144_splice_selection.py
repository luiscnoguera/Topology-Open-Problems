"""Exact finite regression kernels for P1144; not proofs of the topology."""
from fractions import Fraction as Q
import unittest


def compress(x, a, n):
    if x < 0:
        return -compress(-x, a, n)
    if x <= a:
        return x / n
    if x >= 2*a:
        return x
    return a/n + (x-a)*(2-Q(1,n))


def collapse(x, a):
    if x < 0:
        return -collapse(-x, a)
    if x <= a:
        return Q(0)
    if x >= 2*a:
        return x
    return 2*(x-a)


class SpliceSelectionTests(unittest.TestCase):
    def test_variable_cut_reversal(self):
        a = Q(1, 16)
        x, y = -a/2, a/2
        c, s, t = Q(1, 4), Q(1, 2), Q(3, 4)
        mu = lambda u: (u-c)/(1-c)
        for k in range(4, 41):
            n = k*k
            shift = a/k
            first = compress(x, a, n) + shift*(1-mu(s))
            last = compress(y, a, n) + shift*(1-mu(t))
            self.assertLess(last, first)

    def test_collapse(self):
        a = Q(1, 8)
        self.assertEqual(collapse(-a/2, a), collapse(a/2, a))
        for n in range(2, 50):
            for i in range(-30, 31):
                x = a*Q(i, 10)
                self.assertLessEqual(abs(compress(x,a,n)-collapse(x,a)), a/n)

    def test_lacunary_extrema_count_and_ratio(self):
        r = Q(1,100)
        for k in range(2, 7):
            n = 4**k
            for l in range(2, 7):
                m = 2*4**l
                self.assertGreaterEqual(max(n,m),2*min(n,m))
                self.assertFalse((1-4*r)*m <= n+2 and (1-4*r)*n <= m+2)
                count = sum(2*r < Q(2*j+1,4*m) < 1-2*r for j in range(2*m))
                self.assertGreaterEqual(count, 2*m*(1-4*r)-2)

    def test_reanchor_and_relative_splice(self):
        for x in range(-10,11):
            for s in range(6):
                for t in range(6):
                    A = lambda u, z: z+2*u
                    B = lambda u, z: z-u
                    Binv = lambda u, z: z+u
                    K = lambda z: B(t, Binv(s, A(s,z)))
                    Kinv = lambda z: B(s, Binv(t,z))-2*s
                    self.assertEqual(Kinv(K(x)),x)
                    self.assertEqual(B(s,Binv(s,A(s,x))),A(s,x))
                    self.assertEqual(A(t,A(s,x)-2*s),A(t,x))

    def test_fixed_label_path_budget(self):
        paths = [[Q(k*j,50) for j in range(6)] for k in range(5)]
        for j in range(6):
            self.assertLessEqual(abs(paths[0][j]-paths[-1][j]),
                                 sum(abs(paths[k][j]-paths[k+1][j]) for k in range(4)))

if __name__ == "__main__":
    unittest.main()
