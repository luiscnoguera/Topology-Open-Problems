"""Finite regression for invariant equivalence saturation; not a topology proof."""
from itertools import permutations, combinations

def partitions(k):
    if k == 0:
        yield ()
    else:
        for a in partitions(k - 1):
            for b in range(max(a, default=-1) + 2):
                yield a + (b,)

def main():
    n = 5
    pairs = list(combinations(range(n), 2))
    bit = {p: 1 << k for k, p in enumerate(pairs)}
    parts = list(partitions(n))
    masks = [sum(bit[i,j] for i,j in pairs if p[i] == p[j]) for p in parts]
    full = (1 << len(pairs)) - 1
    cases = tests = 0
    for g in permutations(range(n)):
        inv = [r for p,r in zip(parts,masks) if all((p[i]==p[j])==(p[g[i]]==p[g[j]]) for i,j in pairs)]
        for x in range(1 << n):
            if any(((x >> i)&1) != ((x >> g[i])&1) for i in range(n)):
                continue
            forbidden = sum(bit[i,j] for i,j in pairs if (x>>i)&1 or (x>>j)&1)
            adm = [r for r in inv if not(r & forbidden)]
            closures = dict.fromkeys(bit.values(), full)
            for b in closures:
                for r in inv:
                    if r & b:
                        closures[b] &= r
            safe = sum(b for b,c in closures.items() if not(c & forbidden))
            for r in adm:
                assert all(t & ~r == 0 for t in adm) == (safe & ~r == 0)
                for b in bit.values():
                    if r & b:
                        continue
                    c = full
                    for t in inv:
                        if (r|b) & ~t == 0:
                            c &= t
                    assert (not(c & forbidden)) == any((r|b) & ~t == 0 for t in adm)
                    tests += 1
                cases += 1
    print({"admissible_relations": cases, "single_pair_extension_checks": tests})

if __name__ == "__main__":
    main()
