"""Finite regression only: canonical odd-length recursion versus tree parity selector."""
from functools import lru_cache
from random import Random

def sigma(w):
    for mod in (9, 3, 1):
        parity = {}
        for a in w:
            c = a // mod
            parity[c] = parity.get(c, 0) ^ 1
        c = min(c for c, bit in parity.items() if bit)
        w = tuple(a for a in w if a // mod == c)
    return w[0]

@lru_cache(maxsize=150000)
def canonical(w):
    n = len(w)
    if n <= 3:
        return sigma(w)
    z = []
    for j in range(1, n-1):
        if j % 2:
            z.append(sigma((canonical(w[:j]), w[j], canonical(w[j+1:]))))
        else:
            z.append(sigma((canonical(w[:j+1]), w[j], canonical(w[j:]))))
    return canonical(tuple(z))

def main():
    rng = Random(19)
    for n in (7, 9, 11, 13, 15):
        for _ in range(10000):
            w = tuple(rng.randrange(27) for _ in range(n))
            assert canonical(w) == sigma(w), w
        print(n, "10000 passed")

if __name__ == "__main__":
    main()
