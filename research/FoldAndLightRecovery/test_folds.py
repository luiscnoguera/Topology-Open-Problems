"""Exhaustive finite turning-word reduction and composition tests."""
from fractions import Fraction as F
from itertools import product

def pl(vals,t):
    m=len(vals)-1
    if t==1: return vals[-1]
    i=int(t*m)
    return vals[i]+(t*m-i)*(vals[i+1]-vals[i])

def check(vals):
    m=len(vals)-1
    while m>1:
        assert m%2==1
        k=min(range(1,m-1),key=lambda i:abs(vals[i+1]-vals[i]))
        L,B,A,R=vals[k-1:k+3]
        assert min(L,R)<=min(B,A)<max(B,A)<=max(L,R)
        short=vals[:k]+vals[k+2:]
        r=[]
        for i,v in enumerate(vals):
            if i<k:r.append(F(i,m-2))
            elif i<=k+1:r.append((F(k-1)+F(v-L,R-L))/ (m-2))
            else:r.append(F(i-2,m-2))
        assert r[0]==0 and r[-1]==1
        assert all((r[i+1]<r[i])==(i==k) for i in range(m))
        # Equality on retained and deleted vertices, plus midpoints.
        for i in range(2*m+1):
            t=F(i,2*m)
            assert pl(short,pl(r,t))==pl(vals,t)
        vals=short
        m-=2
    assert vals==[0,4]

n=0
for m in (1,3,5,7,9):
    for inner in product(range(5),repeat=m-1):
        vals=[0,*inner,4]
        if not all((vals[i+1]>vals[i] if i%2==0 else vals[i+1]<vals[i]) for i in range(m)):continue
        check(vals); n+=1
print("Checked turning words:",n)
