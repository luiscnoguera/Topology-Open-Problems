#!/usr/bin/env python3
"""Finite regression checks for CATEGORY-CODES and CATEGORY-APPLICATIONS.
Not a Lean proof, not a solution of either pending marginal.

Executed in Python on 2026-12-14:
support matching cases: 5294
dyadic coefficient cases: 702129
multiset counting cases: 100
"""
from itertools import combinations, product
from math import comb


def test_support_matching():
    symbols = tuple(range(6))
    count = 0
    for k in range(1, 5):
        subsets = [
            x for j in range(1, k + 1)
            for x in combinations(symbols, j)
        ]
        for A, B in product(subsets, repeat=2):
            t = max(
                max(min(abs(a-b) for b in B) for a in A),
                max(min(abs(a-b) for a in A) for b in B),
            )
            a0, b0 = min(product(A, B), key=lambda p: abs(p[0]-p[1]))
            pairs = [(a0, b0)]
            pairs += [(a, min(B, key=lambda b: abs(a-b))) for a in A if a != a0]
            pairs += [(min(A, key=lambda a: abs(a-b)), b) for b in B if b != b0]
            assert {a for a, b in pairs} == set(A)
            assert {b for a, b in pairs} == set(B)
            assert len(pairs) <= 2*k-1
            assert max(abs(a-b) for a, b in pairs) == t
            count += 1
    return count


def test_dyadic_obstruction():
    count = 0
    for n in range(1, 11):
        d = 2**n
        for a in range(d+1):
            for b in range(d-a+1):
                c = d-a-b
                values = (a, b, c, d-a, d-b, d-c)
                # Integer arithmetic: spread >= 1/3 in normalized units.
                assert 3*(max(values)-min(values)) >= d
                count += 1
    return count


def test_multiset_count():
    count = 0
    for s in range(1, 11):
        for k in range(1, 11):
            assert comb(s+k-1, k) == sum(
                comb(s, j)*comb(k-1, j-1)
                for j in range(1, min(s, k)+1)
            )
            count += 1
    return count


if __name__ == "__main__":
    print("support matching cases:", test_support_matching())
    print("dyadic coefficient cases:", test_dyadic_obstruction())
    print("multiset counting cases:", test_multiset_count())
