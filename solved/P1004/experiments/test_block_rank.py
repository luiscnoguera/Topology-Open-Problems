"""Finite stress tests of the abstract block scheduler, not metric-space proofs."""
from itertools import product
from functools import lru_cache

ALPHABET = (1, 2)

@lru_cache(None)
def rooted_trees(depth):
    if depth == 0:
        return (frozenset({()}),)
    options = (frozenset(),) + rooted_trees(depth - 1)
    return tuple(frozenset({()} | {(a,) + w for a, subtree in zip(ALPHABET, pair) for w in subtree})
                 for pair in product(options, repeat=len(ALPHABET)))


def ranks(tree):
    result = {}
    for w in sorted(tree, key=len, reverse=True):
        result[w] = max((result[w + (a,)] + 1 for a in ALPHABET if w + (a,) in tree), default=0)
    return result


def step(A, B, state, a):
    endpoints, unfinished = state
    b = unfinished + (a,)
    if b in B:
        return endpoints, b
    e = endpoints + (a,)
    return (e, ()) if e in A else None


def audit(A, B):
    ra, rb = ranks(A), ranks(B)
    alpha, beta = ra[()], rb[()]
    def potential(state):
        e, b = state
        return (beta + 1) * ra[e] + rb[b]
    edges = 0
    @lru_cache(None)
    def height(state):
        nonlocal edges
        children = []
        for a in ALPHABET:
            nxt = step(A, B, state, a)
            if nxt is not None:
                edges += 1
                assert potential(nxt) < potential(state)
                children.append(1 + height(nxt))
        return max(children, default=0)
    h = height(((), ()))
    assert h <= (beta + 1) * alpha + beta
    return h, edges


def full_tree(depth):
    return frozenset(w for n in range(depth + 1) for w in product(ALPHABET, repeat=n))


def main():
    trees = rooted_trees(2)
    edges = 0
    for A, B in product(trees, repeat=2):
        _, count = audit(A, B)
        edges += count
    print(f'{len(trees)} rooted trees, {len(trees)**2} ordered pairs, {edges} checked transitions')
    for a, b in product(range(4), repeat=2):
        h, _ = audit(full_tree(a), full_tree(b))
        assert h == (a+1)*(b+1)-1
    print('16 full-tree cases attain the finite abstract bound')

if __name__ == '__main__':
    main()
