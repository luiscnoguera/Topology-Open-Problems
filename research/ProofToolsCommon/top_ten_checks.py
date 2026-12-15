from itertools import permutations, product, combinations
period_tests=excluded=perms=0
for n in range(2,8):
    for p in permutations(range(n)):
        inv=[p.index(i) for i in range(n)]; bad=False
        for i in range(n):
            x=p[i]; d=1
            while x!=i: x=p[x];d+=1
            thread=[i]
            for j in range(2*n): thread.append(inv[thread[-1]])
            assert all(p[thread[j+1]]==thread[j] for j in range(2*n))
            assert next(k for k in range(1,n+1) if thread[:n]==thread[k:k+n])==d
            period_tests+=1;bad |= d>2
        excluded+=bad;perms+=1
label_tests=families=0
for f in permutations(range(3)):
    for g in permutations(range(3)):
        maps=(f,g)
        for n in range(1,6):
            words=list(product(range(2),repeat=n)); graphs={}
            for w in words:
                pts=set()
                for x in range(3):
                    seq=[x]
                    for b in reversed(w): seq.append(maps[b][seq[-1]])
                    pts.add(tuple(reversed(seq)))
                graphs[w]=pts
            collision=any(f[x]==g[x] for x in range(3))
            for w in words:
                for j in range(n):
                    z=w[:j]+(1-w[j],)+w[j+1:]
                    assert bool(graphs[w]&graphs[z])==collision
                    label_tests+=1
            families+=1
helly_tests=tree_count=0
for code in product(range(5),repeat=3):
    deg=[1]*5
    for x in code:deg[x]+=1
    adj=[set() for _ in range(5)]
    for x in code:
        y=next(i for i,d in enumerate(deg) if d==1);adj[x].add(y);adj[y].add(x);deg[x]-=1;deg[y]-=1
    a,b=[i for i,d in enumerate(deg) if d==1];adj[a].add(b);adj[b].add(a)
    sets=[]
    for mask in range(1,32):
        S={i for i in range(5) if mask>>i&1}; seen={min(S)};todo=list(seen)
        while todo:
            for y in adj[todo.pop()]&S-seen:seen.add(y);todo.append(y)
        if seen==S:sets.append(S)
    for a,b,c in combinations(sets,3):
        if a&b and a&c and b&c:assert a&b&c
        helly_tests+=1
    tree_count+=1
print(dict(permutations=perms,period_tests=period_tests,period_gt2_excluded=excluded,finite_label_families=families,label_tests=label_tests,trees=tree_count,helly_tests=helly_tests))
