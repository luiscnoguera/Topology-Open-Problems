"""Exact integer audit; no numerical optimization or third-party packages."""
from itertools import combinations, product, permutations
from collections import Counter

ends = [(i,i) for i in range(4)] + list(combinations(range(4),2))
pairs = list(combinations(range(4),2))
cuts = [{i} for i in range(4)] + [{0,i} for i in range(1,4)]

def dist2(x,y):
    return 0 if x == y else 1 if set(ends[x]) & set(ends[y]) else 2

def val(i,a,b):
    return int(a != b) if i == 7 else int((a in cuts[i]) != (b in cuts[i]))

def perm_vertex(s,x):
    return s[x] if x < 4 else ends.index(tuple(sorted(s[i] for i in ends[x])))

def perm_cut(s,i):
    return 7 if i == 7 else next(j for j in range(7)
        if all(val(i,a,b)==val(j,s[a],s[b]) for a,b in pairs))

recipe = [
    ("t",4,0,1,0,2),("t",4,0,9,0,4),("t",7,0,1,0,4),
    ("t",4,0,2,4,3),("t",4,0,9,4,3),("t",0,1,5,4,12),
    ("t",8,0,2,4,6),("t",5,4,9,4,4),("t",5,6,7,4,2),
    ("b",4,5,7,8),("b",0,4,7,16),("b",0,4,0,4),
    ("d",4,9,-1),("s",4,9,1),("d",4,5,4),("d",0,4,6),("s",0,4,2)
]
co = Counter()
twoC = 0
def add(i,a,b,w):
    co[(i,*sorted((a,b)))] += w
for s in permutations(range(4)):
    for typ,*args,w in recipe:
        if typ=="t":
            a,b,c,i=args
            a,b,c=[perm_vertex(s,x) for x in (a,b,c)]
            i=perm_cut(s,i)
            assert w>=0
            add(i,b,c,w);add(i,a,b,-w);add(i,a,c,-w)
        elif typ=="b":
            a,b,i=args
            a,b=perm_vertex(s,a),perm_vertex(s,b)
            i=perm_cut(s,i)
            assert w>=0
            add(i,a,b,w)
            twoC-=w*dist2(a,b)
        else:
            a,b=args
            a,b=perm_vertex(s,a),perm_vertex(s,b)
            for i in range(4) if typ=="s" else range(4,7):
                add(i,a,b,w)
            add(7,a,b,-2*w)
assert all(c==0 for (i,a,b),c in co.items() if b>=4)
constant=sum(c*val(i,a,b) for (i,a,b),c in co.items() if b<4)
assert constant==360 and twoC==-672
print("Lower certificate: 360 <= 336*C, exactly.")

# Explicit upper operator: numerator 28*T(p).
def numerator(p,x,y):
    if x==y:return 0
    if x<4 and y<4:return 28*p[x][y]
    if y<4:x,y=y,x
    a,b=ends[x];c,d=ends[y]
    if x<4:
        return 13*(p[x][c]+p[x][d])+sum(p[x][k] for k in range(4) if k not in (c,d))
    S=set((a,b))&set((c,d))
    if S:
        i=next(iter(S));j=next(iter(set((a,b))-{i}));k=next(iter(set((c,d))-{i}))
        return 3*(p[i][j]+p[i][k])+9*p[j][k]
    return 6*sum(p[i][j] for i in (a,b) for j in (c,d))

for i in range(7):
    p=[[val(i,a,b) for b in range(4)] for a in range(4)]
    Q=[[numerator(p,x,y) for y in range(10)] for x in range(10)]
    assert all(Q[x][y]>=0 and Q[x][y]==Q[y][x] for x,y in product(range(10),repeat=2))
    assert all(Q[x][x]==0 for x in range(10))
    assert all(Q[x][z]<=Q[x][y]+Q[y][z] for x,y,z in product(range(10),repeat=3))
    assert all(Q[a][b]==28*p[a][b] for a,b in product(range(4),repeat=2))
p=[[val(7,a,b) for b in range(4)] for a in range(4)]
assert all(numerator(p,x,y)<=15*dist2(x,y) for x,y in product(range(10),repeat=2))
print("Upper certificate: 7000 cut triangles and 100 norm bounds, exactly.")
