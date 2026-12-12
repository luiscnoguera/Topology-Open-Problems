"""Small independent controls, not a proof of the infinite topological theorem."""
from itertools import product


def topologies(n):
    allsets = list(range(1 << n))
    full = (1 << n) - 1
    for mask in range(1 << (1 << n)):
        if not (mask & 1 and mask >> full & 1):
            continue
        t = [s for s in allsets if mask >> s & 1]
        if all((mask >> (a | b) & 1) and (mask >> (a & b) & 1)
               for a in t for b in t):
            yield set(t)


def sub(a, b):
    return a & ~b == 0


T = {n: list(topologies(n)) for n in (1, 2, 3)}
count = pair_checks = 0
for n, m in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)]:
    for p in product(range(m), repeat=n):
        if len(set(p)) != m:
            continue
        pull = lambda U: sum(1 << i for i in range(n) if U >> p[i] & 1)
        for S in T[n]:
            for R in T[m]:
                if not all(pull(U) in S for U in R):
                    continue
                # In a finite space every subset is compact, and cozeros are clopen.
                P = [D for D in S if ((1 << n) - 1) ^ D in S]
                Cz = [U for U in R if ((1 << m) - 1) ^ U in R]
                profiles = {U: sum(1 << i for i, D in enumerate(P) if sub(D, pull(U)))
                            for U in Cz}
                for U, V in product(Cz, repeat=2):
                    assert sub(profiles[U], profiles[V]) == sub(U, V)
                    pair_checks += 1
                count += 1
assert count == 1546 and pair_checks == 8584
print("continuous surjections:", count, "profile comparisons:", pair_checks)
profiles = [0, 1, 2, 3]
checks = 0
for P in product(profiles, repeat=4):
    for H in range(16):
        for u in range(4):
            if not H >> u & 1:
                continue
            bad = [v for v in range(4) if not H >> v & 1]
            no_bad = not any(sub(P[u], P[v]) for v in bad)
            has_finite = any(sub(F, P[u]) and not any(sub(F, P[v]) for v in bad)
                             for F in profiles)
            assert no_bad == has_finite
            checks += 1
assert checks == 8192
assert all(any(sub(F, V) for V in (1, 2)) for F in (1, 2))
assert not any(sub(3, V) for V in (1, 2))
print("abstract finite certificate/closure checks:", checks)
print("single tests feasible; simultaneous test infeasible")
