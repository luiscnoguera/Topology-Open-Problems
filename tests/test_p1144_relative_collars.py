"""Finite rational oracles for the relative-collar manuscript (not the proofs)."""
from fractions import Fraction as Q
from itertools import product
from math import floor


def tri(m, x):
    q = m*x
    k = floor(q)
    return 2*min(q-k, k+1-q)


def exact_cell_min(m, left, right, first):
    # Independent minimum oracle: a triangular wave is affine between
    # its half-integer knots. Check endpoints and all interior knots.
    values = [left, right]
    start = floor(2*m*left)-1
    end = floor(2*m*right)+1
    values.extend(Q(k, 2*m) for k in range(start, end+1)
                  if left <= Q(k, 2*m) <= right)
    return min(tri(m, x) if first else 1-tri(m, x) for x in values)


def test_variable_tilted_grid_all_phases():
    checked = 0
    for m in range(1, 25):
        h = Q(1, 24*m)
        for j in range(-24, 48):
            center = h*(j+Q(3, 2))
            first = tri(m, center) >= Q(1, 2)
            left, right = center-Q(3, 2)*h, center+Q(3, 2)*h
            assert exact_cell_min(m, left, right, first) >= Q(3, 8)
            checked += 1
    print("variable tilted grid exact cell minima:", checked)


def cantor_intervals(n):
    intervals = [(Q(0), Q(1))]
    for _ in range(n):
        result = []
        for a, b in intervals:
            d = (b-a)/3
            result.extend([(a, a+d), (b-d, b)])
        intervals = result
    return intervals


def distribution(intervals, t):
    return sum(max(Q(0), min(t, b)-a) for a, b in intervals) / sum(b-a for a, b in intervals)


def test_cantor_diagonal_budgets():
    checked = 0
    for n in range(1, 9):
        intervals = cantor_intervals(n)
        next_intervals = cantor_intervals(n+1)
        length = sum(b-a for a, b in intervals)
        assert length == Q(2, 3)**n
        assert length*Q(3, 2)**n == 1
        assert Q(3, 8)*length*Q(3, 2)**n == Q(3, 8)
        # Both distributions are piecewise affine. Checking every
        # breakpoint checks the full uniform distance exactly.
        endpoints = set(t for ab in next_intervals + intervals for t in ab)
        assert max(abs(distribution(intervals,t)-distribution(next_intervals,t))
                   for t in endpoints) <= Q(1, 2)**n
        for (_, b), (a, _) in zip(intervals, intervals[1:]):
            assert distribution(intervals, b) == distribution(intervals, a)
            checked += 1
    print("Cantor gap checks:", checked, "stage budgets: 8")


def bump(x):
    return max(Q(0), min(Q(1), Q(2)-abs(x)))


def shear_y(y):
    return bump(y)


def local_right(x, y, d):
    return x+d*shear_y(y)*bump(x)


def corrected_right(x, y, d):
    z = local_right(x, y, d)
    return z-d*shear_y(y)*bump(z)


def patched(x, y, d):
    # Overlap [-1/2,1/2], correction in physical coordinates.
    # The independent analytic test below checks all breakpoints.
    return x if x <= 0 else corrected_right(x, y, d)


def inverse_monotone_pl(value, knots, fn):
    xs = sorted(set(knots))
    for a,b in zip(xs,xs[1:]):
        fa,fb = fn(a),fn(b)
        assert fa < fb
        if fa <= value <= fb:
            return a+(value-fa)*(b-a)/(fb-fa)
    raise AssertionError("value outside brackets")


def test_relative_collar_and_inverse():
    checked = 0
    for y, d in product((Q(i, 4) for i in range(-8, 9)),
                        (Q(i, 64) for i in range(-4, 5))):
        knots = [Q(-3), Q(-2), Q(-1), Q(0), Q(1), Q(2), Q(3)]
        fn = lambda x: local_right(x, y, d)
        # E is piecewise affine. Pull its knots back through F2,
        # so this is the exact full break set of the corrected map.
        pulled = [inverse_monotone_pl(k, knots, fn) for k in knots]
        all_knots = sorted(set(knots+pulled))
        assert all(patched(a,y,d)<patched(b,y,d)
                   for a,b in zip(all_knots,all_knots[1:]))
        for x in (Q(k,16) for k in range(-48,49)):
            if abs(x)<=Q(1,2):
                assert corrected_right(x,y,d)==x
            z=patched(x,y,d)
            assert inverse_monotone_pl(z,all_knots,lambda a:patched(a,y,d))==x
            if x>=0:
                assert abs(z-local_right(x,y,d))<=abs(d)
            checked += 1
    print("relative collar exact inverses:", checked)



def clip(x):
    return max(Q(0),min(Q(1),x))


def dist_grid(x, offset, step):
    q=(x-offset)/step
    k=floor(q)
    return step*min(q-k,k+1-q)


def excursion_profile(x):
    k=floor(x); u=x-k
    return (-1 if k%2 else 1)*4*u*(1-u), (-1 if k%2 else 1)*4*(1-2*u)


def excursion_field(x,y,first):
    c=clip(3-12*dist_grid(x,Q(0),Q(1)))
    offset=Q(-1,2) if first else Q(1,2)
    alpha=clip(2*dist_grid(x,offset,Q(2)))
    b=clip(4*(y if first else -y)-1)
    rho=clip(2-abs(y))
    chi=rho*max(c,alpha*b)
    return chi, chi*excursion_profile(x)[1]


def test_fixed_interface_excursion():
    witnesses=0; barriers=0; collar=0
    for m in range(1,13):
        for k in range(0, 48*m+1):
            t=Q(k,48*m)
            p,dp=excursion_profile(m*t)
            y=p/m
            assert abs(y)<=Q(1,m)
            assert excursion_field(m*t,m*y,p>=0)==(Q(1),dp)
            witnesses+=1
        for k,j in product(range(-8,9),range(-12,13)):
            y=Q(j,4)
            assert excursion_field(2*k-Q(1,2),y,True)==(0,0)
            assert excursion_field(2*k+Q(1,2),y,False)==(0,0)
            barriers+=2
        for k,j in product(range(-48,49),range(-4,5)):
            x,y=Q(k,12),Q(j,16)
            assert excursion_field(x,y,True)==excursion_field(x,y,False)
            collar+=1
    print("fixed-interface exact path values:",witnesses,
          "barrier values:",barriers,"collar equalities:",collar)

if __name__ == "__main__":
    test_variable_tilted_grid_all_phases()
    test_cantor_diagonal_budgets()
    test_relative_collar_and_inverse()
    test_fixed_interface_excursion()
