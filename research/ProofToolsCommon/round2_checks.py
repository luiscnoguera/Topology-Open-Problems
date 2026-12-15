from itertools import product, combinations
from fractions import Fraction as Q
counts={'semilattice_tables':0,'associative_tables':0,'associativity_triples':0,'fan_subsets':0,'fan_pair_unions':0,'interpolation_checks':0}
for n in range(2,5):
    pairs=list(combinations(range(n),2))
    for vals in product(range(n),repeat=len(pairs)):
        M=[[a if a==b else None for b in range(n)] for a in range(n)]
        for (a,b),v in zip(pairs,vals): M[a][b]=M[b][a]=v
        ok=True
        for a,b,c in product(range(n),repeat=3):
            counts['associativity_triples']+=1
            ok &= M[M[a][b]][c]==M[a][M[b][c]]
        counts['semilattice_tables']+=1
        if ok: counts['associative_tables']+=1
for heights in product(range(1,3),repeat=3):
    X=[(-1,0)]+[(b,h) for b,H in enumerate(heights) for h in range(1,H+1)]
    subsets=[frozenset(x for j,x in enumerate(X) if mask>>j&1) for mask in range(1,1<<len(X))]
    def R(A):
        h=min(t for b,t in A)
        return (-1,0) if h==0 else (min(b for b,t in A),h)
    for A in subsets:
        assert R(A) in X and R({R(A)})==R(A)
        if len(A)==1: assert R(A)==next(iter(A))
        counts['fan_subsets']+=1
        for B in subsets:
            assert R(A|B)==R({R(A),R(B)})
            counts['fan_pair_unions']+=1
for n in range(1,5):
    for xs in combinations(range(-3,4),n):
        for ys in product(range(-1,2),repeat=n):
            for k,x in enumerate(xs):
                result=Q(0)
                for j,y in enumerate(ys):
                    term=Q(y)
                    for i,z in enumerate(xs):
                        if i!=j: term*=Q(x-z,xs[j]-z)
                    result+=term
                assert result==ys[k]
                counts['interpolation_checks']+=1
print(counts)
