"""Exact finite regressions for the pair rules (not proofs of infinite topology)."""
from itertools import product
from collections import Counter

def words(rank, length):
    if length == 0:
        yield ()
        return
    letters = tuple(range(1, rank+1)) + tuple(range(-rank, 0))
    for w in words(rank, length-1):
        for x in letters:
            if not w or w[-1] != -x:
                yield w+(x,)

def syllables(w):
    result = []
    for x in w:
        a, e = abs(x), (1 if x>0 else -1)
        if result and result[-1][0]==a:
            result[-1]=(a,result[-1][1]+e)
        else:
            result.append((a,e))
    return result

def binomial(n,k):
    r=1
    for i in range(k):
        r=r*(n-i)//(i+1)
    return r

def coefficient(w,target):
    dp=[1]+[0]*len(target)
    for x in w:
        a,e=abs(x),(1 if x>0 else -1)
        nxt=[0]*len(dp)
        for j,v in enumerate(dp):
            if not v: continue
            nxt[j]+=v
            k=1
            while j+k<=len(target) and target[j+k-1]==a:
                nxt[j+k]+=v*binomial(e,k)
                k+=1
        dp=nxt
    return dp[-1]

def main():
    count=0
    for length in range(1,8):
        for w in words(3,length):
            runs=syllables(w)
            expected=1
            for _,e in runs: expected*=e
            assert expected and coefficient(w,tuple(a for a,_ in runs))==expected,w
            count+=1
    print('Magnus reduced words:',count)
    count2=0
    for n in range(4):
        for raw in product(range(3),repeat=2*n+1):
            P,N=raw[:n+1],raw[n+1:]
            A=Counter(P); A.subtract(N)
            B=Counter(raw)
            for x in range(3):
                A2=Counter(P+(x,)); A2.subtract(N+(x,))
                assert A==A2
                B2=Counter(raw+(x,x))
                assert all(B[k]%2==B2[k]%2 for k in range(3))
                count2+=1
    print('Signed and Boolean pair insertions:',count2)
if __name__=='__main__': main()
