"""Combinatorial test of nonvertex phase fibres in products of graph covers."""
from itertools import permutations, product
from math import gcd
from collections import deque, Counter

counts=Counter()
for n in range(1,5):
    for a,b in product(permutations(range(n)),repeat=2):
        g=list(zip(a,b))
        d={0:0}; q=deque([0])
        while q:
            u=q.popleft()
            for v in g[u]:
                if v not in d:
                    d[v]=d[u]+1
                    q.append(v)
        if len(d)<n:
            continue
        per=0
        for u,vs in enumerate(g):
            for v in vs:
                per=gcd(per,d[u]+1-d[v])
        counts[per]+=1
        edges=[(u,label,v) for u,vs in enumerate(g) for label,v in enumerate(vs)]
        adj={(t,u,e):[] for t in range(2) for u in range(n) for e in range(2*n)}
        for u in range(n):
            for e,(s,l,v) in enumerate(edges):
                for ee,(ss,ll,vv) in enumerate(edges):
                    if ss==u:
                        x=(0,u,e); y=(1,s,ee)
                        adj[x].append(y); adj[y].append(x)
                    if vv==u:
                        x=(1,u,e); y=(0,v,ee)
                        adj[x].append(y); adj[y].append(x)
        seen={(0,0,0)}; q=deque(seen)
        while q:
            for v in adj[q.popleft()]:
                if v not in seen:
                    seen.add(v); q.append(v)
        assert len(seen)*per==4*n*n,(n,per,len(seen))
assert counts=={1:411,2:37,3:2,4:6}
print(sum(counts.values()),dict(counts))
