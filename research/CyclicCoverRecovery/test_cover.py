"""Finite graph controls, not a proof of the infinite construction."""
from collections import deque
from math import gcd

def cover(g,p,voltage):
    return [[p*v+(r+voltage[u][a])%p for a,v in enumerate(g[u])]
            for u in range(len(g)) for r in range(p)]

def distances(g):
    d={0:0}; q=deque([0])
    while q:
        u=q.popleft()
        for v in g[u]:
            if v not in d: d[v]=d[u]+1; q.append(v)
    assert len(d)==len(g)
    return d

def period(g):
    d=distances(g); r=0
    for u,vs in enumerate(g):
        for v in vs: r=gcd(r,d[u]+1-d[v])
    return abs(r)

def sync(g):
    n=len(g)
    rev=[[0,0] for _ in g]
    for u,vs in enumerate(g):
        for a,v in enumerate(vs): rev[v][a]=u
    seen={(0,0)}; q=deque(seen)
    while q:
        u,v=q.popleft()
        for x in g[u]:
            for y in rev[v]:
                if (x,y) not in seen: seen.add((x,y)); q.append((x,y))
    return len(seen)

g=[[0,0]]
for p in [2,3,5]:
    # One a edge has voltage 1; all b edges have voltage 0.
    # The b-loops remain loops, so the circle degree stays primitive.
    volt=[[int(u==0 and a==0) for a in range(2)] for u in range(len(g))]
    g=cover(g,p,volt)
    assert period(g)==1
    assert sync(g)==len(g)**2
    print("vertices",len(g),"period",period(g),"synchronized",sync(g))
# Negative control: both loops get voltage 1, producing period 2.
bad=cover([[0,0]],2,[[1,1]])
assert period(bad)==2 and sync(bad)<len(bad)**2
print("periodic negative control passed")
