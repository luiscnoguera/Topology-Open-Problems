"""Exact finite regression, not a proof of the infinite recurrence."""
from functools import lru_cache
from itertools import product

def m(x, y, z):
    return z if x == y else x

@lru_cache(None)
def r(w):
    if len(w) == 1:
        return w[0]
    if len(w) == 3:
        return m(*w)
    a = []
    for j in range(1, len(w)-1):
        if j % 2:
            a.append(m(r(w[:j]), w[j], r(w[j+1:])))
        else:
            a.append(m(r(w[:j+1]), w[j], r(w[j:])))
    return r(tuple(a))

def main():
    for n in range(1, 202, 2):
        for b in (0, 1):
            w = tuple(b ^ (i % 2) for i in range(n))
            assert r(w) == b
    count = 0
    for n in range(1, 12, 2):
        for w in product(range(2), repeat=n):
            v = []
            for x in w:
                if v and v[-1] == x:
                    v.pop()
                else:
                    v.append(x)
            assert len(v) % 2 and r(w) == v[0], w
            count += 1
    print({"alternating_cases": 202, "all_odd_binary_words_through_11": count})

if __name__ == "__main__":
    main()
