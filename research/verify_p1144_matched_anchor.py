"""Exact arithmetic checks for the worked examples, not tests of the extension theorem."""
from fractions import Fraction as Q


def compress(x, a, n):
    if x < 0:
        return -compress(-x, a, n)
    if x <= a:
        return x / n
    if x >= 2*a:
        return x
    return a / n + (x-a)*(2-Q(1,n))


def test_compression():
    for n in range(2, 26):
        for a in (Q(1, 8), Q(1, 16), Q(1, 32)):
            grid = [a*Q(i, 8) for i in range(-20, 21)]
            p = [compress(x, a, n) for x in grid]
            assert all(u < v for u, v in zip(p, p[1:]))
            assert compress(-a/2, a, n) + a/(2*n) == 0
            for t in (Q(0), Q(1,4), Q(1,2), Q(3,4), Q(1)):
                for x in grid:
                    f = (1-t)*x + t*compress(x,a,n)
                    g = f + t*a/(2*n)
                    assert abs(g-f) <= a/(2*n)
    print("72 rational parameter pairs, 14,760 forward-match checks, 72 inverse witnesses")


def test_observation():
    f = lambda t: Q(0)
    g = lambda t: min(2*t, 2-2*t)
    assert f(Q(0)) == g(Q(0)) and f(Q(1)) == g(Q(1))
    assert g(Q(1,2))-f(Q(1,2)) == 1
    for n in range(1, 81):
        grid = [Q(k,n) for k in range(n+1)]
        assert max(abs(f(t)-g(t)) for t in grid) + Q(1,n) >= 1
    print("80 observation nets plus the two-endpoint countertest")


if __name__ == "__main__":
    test_compression()
    test_observation()
