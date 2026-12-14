"""Independent finite-poset regression of the FC2 criterion.
Run with Python 3, no dependencies. Natural labels cover all isomorphism types.
This is a finite check, not a formal proof of the general theorem.
"""
from itertools import product, combinations


def posets(n):
    pairs = list(combinations(range(n), 2))
    for bits in product((0, 1), repeat=len(pairs)):
        r = {(i, i) for i in range(n)} | {p for p, b in zip(pairs, bits) if b}
        if all((a, c) in r for a, b in r for bb, c in r if b == bb):
            yield r


def check(n, m):
    count = eff = 0
    for rx in posets(n):
        for ry in posets(m):
            for f in product(range(m), repeat=n):
                if len(set(f)) != m or any((f[a], f[b]) not in ry for a, b in rx):
                    continue
                count += 1
                chains = all(
                    any(f[a] == u and f[b] == v and f[c] == w
                        and (a, b) in rx and (b, c) in rx
                        for a, b in rx for bb, c in rx if b == bb)
                    for u, v in ry for vv, w in ry if v == vv
                )
                for y in range(m):
                    U = {b for a, b in rx if f[a] == y}
                    K = {
                        z for z in range(m)
                        if all(any(a in U and f[a] == z and f[b] == t
                                   for a, b in rx)
                               for zz, t in ry if zz == z)
                    }
                    if any(z not in K for yy, z in ry if yy == y):
                        break
                else:
                    eff += 1
                    assert chains, (rx, ry, f)
                    continue
                assert not chains, (rx, ry, f)
    return count, eff


if __name__ == "__main__":
    total = effective = 0
    for n, m in [(3, 2), (3, 3), (4, 2), (4, 3), (5, 3)]:
        c, e = check(n, m)
        print(n, m, c, e)
        total += c
        effective += e
    assert total == 34054
    print("total:", total, "effective:", effective, "mismatches: 0")
