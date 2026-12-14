"""Exhaustive finite synchronization control (n <= 4)."""
from itertools import permutations, product
from collections import deque, Counter
from math import gcd

for n in range(1,5):
    counts=Counter()
    for a,b in product(permutations(range(n)),repeat=2):
        g=list(zip(a,b))
        dist={0:0}
        q=deque([0])
        while q:
            u=q.popleft()
            for v in g[u]:
                if v not in dist:
                    dist[v]=dist[u]+1
                    q.append(v)
        if len(dist)<n:
            continue
        d=0
        for u in range(n):
            for v in g[u]:
                d=gcd(d,dist[u]+1-dist[v])
        inv=[tuple(p.index(i) for p in (a,b)) for i in range(n)]
        seen={(0,0)}
        q=deque(seen)
        while q:
            u,v=q.popleft()
            for x,y in product(g[u],inv[v]):
                if (x,y) not in seen:
                    seen.add((x,y))
                    q.append((x,y))
        assert (len(seen)==n*n)==(d==1)
        assert len(seen)*d==n*n
        counts[d]+=1
    print(n,dict(counts),"total",sum(counts.values()))
