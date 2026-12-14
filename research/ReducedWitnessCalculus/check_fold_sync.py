#!/usr/bin/env python3
"""Exact free-space graph checks for unit-star traversals, not a Lean proof."""
from collections import deque
from fractions import Fraction as Q
from itertools import permutations, product


def walk(order):
    # Starts at center, visits each listed tip, ends at last tip.
    return tuple((a, l, h) for i, a in enumerate(order)
                 for l, h in (((0, 1), (1, 0)) if i+1 < len(order) else ((0, 1),)))


def feasible(paths, cell, delta, fixed=None):
    fixed = fixed or {}
    arms, bounds = [], []
    for i, j in enumerate(cell):
        a, u, v = paths[i][j]
        arms.append(a)
        if i in fixed:
            t = u if fixed[i] == 0 else v
            bounds.append((Q(t), Q(t)))
        else:
            bounds.append((Q(min(u,v)), Q(max(u,v))))
    lo, hi = bounds[0]
    for a, (l, h) in zip(arms[1:], bounds[1:]):
        if a == arms[0]:
            lo, hi = max(lo,l-delta), min(hi,h+delta)
        else:
            hi = min(hi,delta-l)
    return lo <= hi


def synchronize(paths, delta):
    r = len(paths)
    start, end = (0,)*r, tuple(len(p)-1 for p in paths)
    if not feasible(paths,start,delta,dict.fromkeys(range(r),0)):
        return False
    if not feasible(paths,end,delta,dict.fromkeys(range(r),1)):
        return False
    todo, seen = deque([start]), {start}
    while todo:
        cell = todo.popleft()
        if cell == end:
            return True
        for i in range(r):
            for step in (-1,1):
                j = cell[i]+step
                if not 0 <= j < len(paths[i]):
                    continue
                nxt = cell[:i]+(j,)+cell[i+1:]
                if nxt in seen:
                    continue
                if feasible(paths,cell,delta,{i: int(step==1)}):
                    seen.add(nxt)
                    todo.append(nxt)
    return False


def main():
    orders = tuple(permutations('ABC'))
    paths = {o:walk(o) for o in orders}
    count = 0
    for a,b in product(orders, repeat=2):
        assert synchronize([paths[a],paths[b]],Q(1,2)) == (a==b)
        assert synchronize([paths[a],paths[b]],Q(2))
        if a[-1] == b[-1]:
            assert synchronize([paths[a],paths[b]],Q(1))
        count += 2 + (a[-1]==b[-1])
    p,q = paths[('A','B','C')], paths[('B','A','C')]
    for seq,delta,expected in [([p]*4,Q(0),True),([p,p,p,q],Q(1,2),False),
                               ([p,p,p,q],Q(1),True),([p,q,p,q],Q(2),True)]:
        assert synchronize(seq,delta)==expected
        count+=1
    print(f'{count} exact free-space assertions passed')
    print('ABC vs BAC at delta=1/2:',synchronize([p,q],Q(1,2)))
    print('ABC vs BAC at delta=1:',synchronize([p,q],Q(1)))
    print('4 synchronized paths at delta=1/2:',synchronize([p,p,p,q],Q(1,2)))


if __name__ == '__main__':
    main()
