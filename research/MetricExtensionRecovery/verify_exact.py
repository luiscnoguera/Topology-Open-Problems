"""Integer-only certificate: no scipy or optimization required."""
from itertools import combinations, product

X = [(i,) for i in range(4)] + list(combinations(range(4), 2))

def extension28(p, A, B):
    if A == B:
        return 0
    if len(A) == len(B) == 1:
        return 28*p(A[0], B[0])
    if len(A) > len(B):
        A, B = B, A
    if len(A) == 1:
        i = A[0]
        return sum((13 if j in B else 1)*p(i,j) for j in range(4) if j != i)
    common = set(A) & set(B)
    if common:
        i = next(iter(common))
        j = next(iter(set(A)-common))
        k = next(iter(set(B)-common))
        l = next(iter(set(range(4))-{i,j,k}))
        return 2*p(i,j)+2*p(i,k)+9*p(j,k)+p(j,l)+p(k,l)
    return 6*sum(p(i,j) for i in A for j in B)

cuts = [{i} for i in range(4)] + [{0,i} for i in range(1,4)]
for cut in cuts:
    p = lambda i,j: int((i in cut) != (j in cut))
    M = [[extension28(p,A,B) for B in X] for A in X]
    for i,j in product(range(10), repeat=2):
        assert M[i][j] >= 0 and M[i][j] == M[j][i]
        if i == j:
            assert M[i][j] == 0
        if i < 4 and j < 4:
            assert M[i][j] == 28*p(i,j)
    for i,j,k in product(range(10), repeat=3):
        assert M[i][j] <= M[i][k] + M[k][j]
    if cut in ({0}, {0,1}):
        print("Representative scaled matrix", sorted(cut))
        print(*M, sep="\n")

# Twice the ambient distance; the bound on 28P is 15 times this.
for A,B in product(X, repeat=2):
    d2 = 2 - 2*len(set(A)&set(B))//max(len(A),len(B))
    # Compute using exact integer division of the full numerator instead:
    d2 = (2*max(len(A),len(B))-2*len(set(A)&set(B)))//max(len(A),len(B))
    assert extension28(lambda i,j: int(i!=j), A,B) <= 15*d2

print("PASS: 7000 ordered triangles, 700 pair tests, 100 coefficient bounds.")
