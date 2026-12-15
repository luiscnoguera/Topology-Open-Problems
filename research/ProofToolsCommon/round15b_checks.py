from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import gcd

@lru_cache(None)
def digits(n):
    a=[]
    while n>=4:
        a.append(n%4); n//=4
    return tuple(a)

@lru_cache(None)
def row3(n):
    s=tuple((i, 1 if c==1 else 3) for i,c in enumerate(digits(n)) if c in (1,2))
    ok=all(abs(a-b)<=d3(i,j)<=a+b for (i,a),(j,b) in combinations(s,2))
    return dict(s) if ok else {}, ok

def d3(i,j):
    if i==j:return 0
    if i<j:i,j=j,i
    return row3(i)[0].get(j,2)

tri=0
for i,j,k in combinations(range(420),3):
    a,b,c=d3(i,j),d3(i,k),d3(j,k)
    assert abs(a-b)<=c<=a+b
    tri+=1
ok3=bad3=0
for v in product((1,2,3),repeat=6):
    n=4**6+sum({1:1,2:0,3:2}[a]*4**i for i,a in enumerate(v))
    ok=all(abs(v[i]-v[j])<=d3(i,j)<=v[i]+v[j] for i,j in combinations(range(6),2))
    assert row3(n)[1]==ok
    assert tuple(d3(n,i) for i in range(6))==(v if ok else (2,)*6)
    if ok:ok3+=1
    else:bad3+=1

@lru_cache(None)
def rational(k):
    assert k>0
    s=2
    while True:
        for p in range(1,s):
            q=s-p
            if gcd(p,q)==1:
                k-=1
                if k==0:return Q(p,q)
        s+=1

@lru_cache(None)
def oddprime(i):
    p=3;count=-1
    while True:
        if all(p%d for d in range(3,int(p**.5)+1,2)):
            count+=1
            if count==i:return p
        p+=2

@lru_cache(None)
def support(n):
    while n%2==0:n//=2
    s=[]; i=0
    while n>1:
        p=oddprime(i);e=0
        while n%p==0:e+=1;n//=p
        if e:s.append((i,rational(e)))
        i+=1
    return tuple(s)

@lru_cache(None)
def validq(n):
    s=support(n)
    return bool(s) and all(abs(a-b)<=dq(i,j)<=a+b for (i,a),(j,b) in combinations(s,2))

@lru_cache(None)
def dq(i,j):
    if i==j:return Q(0)
    if i<j:return dq(j,i)
    if validq(i):return min(a+dq(k,j) for k,a in support(i))
    return 1+dq(0,j)

qtri=0
for i,j,k in combinations(range(64),3):
    a,b,c=dq(i,j),dq(i,k),dq(j,k)
    assert a>0 and b>0 and c>0 and abs(a-b)<=c<=a+b
    qtri+=1
okq=badq=0
for es in product(range(1,6),repeat=3):
    v=tuple(rational(e) for e in es)
    n=2
    for i,e in enumerate(es):n*=oddprime(i)**e
    ok=all(abs(v[i]-v[j])<=dq(i,j)<=v[i]+v[j] for i,j in combinations(range(3),2))
    assert validq(n)==ok
    if ok:
        assert tuple(dq(n,i) for i in range(3))==v
        okq+=1
    else:
        assert all(dq(n,j)==1+dq(0,j) for j in range(3))
        badq+=1
print(dict(integer_triangles=tri,integer_valid=ok3,integer_rejected=bad3,rational_triangles=qtri,rational_valid=okq,rational_rejected=badq))
