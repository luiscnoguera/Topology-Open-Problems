"""Exhaustive regression of recursive CAP on finite naturally labelled posets.
Run with Python 3. Tests every subset, four levels, independently of chain DP."""
from itertools import product, combinations

def posets(n):
    p = list(combinations(range(n), 2))
    for bits in product((0, 1), repeat=len(p)):
        r = {(i, i) for i in range(n)} | {ab for ab, b in zip(p, bits) if b}
        if all((a, c) in r for a, b in r for d, c in r if b == d):
            yield r

def test(n, m):
    count = 0
    passed = [0]*4
    for rx in posets(n):
        for ry in posets(m):
            for f in product(range(m), repeat=n):
                if len(set(f)) != m or any((f[a], f[b]) not in ry for a, b in rx):
                    continue
                count += 1
                K = [{f[a] for a in range(n) if U >> a & 1} for U in range(1 << n)]
                for k in range(1, 5):
                    Knew = []
                    for U in range(1 << n):
                        Z = set()
                        for z in range(m):
                            V = sum(1 << b for b in range(n) if any(
                                U >> a & 1 and f[a] == z and (a,b) in rx for a in range(n)))
                            if all(t in K[V] for s,t in ry if s == z):
                                Z.add(z)
                        Knew.append(Z)
                    K = Knew
                    for U in range(1 << n):
                        expected = set()
                        for z in range(m):
                            for tail in product(range(m), repeat=k):
                                path = (z,) + tail
                                if not all((a,b) in ry for a,b in zip(path,path[1:])):
                                    continue
                                xs = {a for a in range(n) if U >> a & 1 and f[a] == z}
                                for t in tail:
                                    xs = {b for a in xs for b in range(n)
                                          if (a,b) in rx and f[b] == t}
                                if not xs:
                                    break
                            else:
                                expected.add(z)
                        assert expected == K[U], (rx,ry,f,U,k,expected,K[U])
                    passed[k-1] += len(K[-1]) == m
    return count, passed

if __name__ == "__main__":
    total = 0
    for n,m in [(2,2),(3,2),(3,3),(4,2)]:
        result = test(n,m)
        print(n,m,result)
        total += result[0]
    assert total == 481
    print("481 maps; all subsets; four levels; zero discrepancies")
