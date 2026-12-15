# Exact finite pair/triple order-type enumeration for Fubini powers.
# Python 3, no dependencies. n=1..4 default.
from functools import lru_cache
import sys

@lru_cache(None)
def paths(a,b,c):
    if a==b==c==0:return ((),)
    out=[]
    for m in range(1,8):
        x,y,z=((m>>i)&1 for i in range(3))
        if a>=x and b>=y and c>=z:
            out.extend((m,)+p for p in paths(a-x,b-y,c-z))
    return tuple(out)

def proj(w,i,j):
    return tuple(v for m in w if (v:=((m>>i)&1)+2*((m>>j)&1)))

def inc(p):
    return next((m for m in p if m!=3),0)==1

def signs(p,n):
    x=[i for i,m in enumerate(p) if m&1]
    y=[i for i,m in enumerate(p) if m&2]
    assert len(x)==len(y)==n
    return tuple((b>a)-(b<a) for a,b in zip(x,y))

def canonical(s):
    out=[]
    i=0
    while i<len(s):
        if s[i]==0:
            out.append(3)
            i+=1
        else:
            j=i+1
            while j<len(s) and s[j]==s[i]:j+=1
            a,b=(1,2) if s[i]>0 else (2,1)
            out.extend([a]*(j-i)+[b]*(j-i))
            i=j
    return tuple(out)

for n in range(1,int(sys.argv[1])+1 if len(sys.argv)>1 else 5):
    ps=sorted(p for p in paths(n,n,0) if inc(p))
    rules={}
    for w in paths(n,n,n):
        p,q=proj(w,0,1),proj(w,1,2)
        if inc(p) and inc(q):rules.setdefault((p,q),set()).add(proj(w,0,2))
    def hull(p):
        h={p}
        while True:
            new=h|set().union(*(rules.get((a,b),set()) for a in h for b in h))
            if new==h:return frozenset(h)
            h=new
    hs=set(map(hull,ps))
    mins=[h for h in hs if not any(j<h for j in hs)]
    print(n,len(ps),len(rules),len(mins),{len(h) for h in mins},'antiatoms',2*len(mins),flush=True)
    assert all(canonical(signs(p,n)) in hull(p) for p in ps)
    assert {next(iter(h)) for h in mins if len(h)==1}=={canonical(signs(p,n)) for p in ps}
    assert all(len(h)==1 for h in mins)
    assert 2*len(mins)==3**n-1
    paths.cache_clear()
