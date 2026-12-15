from itertools import combinations, product
from fractions import Fraction as Q

V = tuple(range(4))
B = list(combinations(V, 2))
X = [frozenset([a]) for a in V] + [frozenset(e) for e in B]

def cut(T):
    return {e: int((e[0] in T) != (e[1] in T)) for e in B}

def extend28(p, x, y):
    if x == y:
        return 0
    def d(a,b):
        return p[tuple(sorted((a,b)))]
    if len(x) > len(y):
        x,y=y,x
    if len(y) == 1:
        return 28*d(next(iter(x)),next(iter(y)))
    if len(x) == 1:
        a=next(iter(x)); b,c=sorted(y)
        if a in y:
            b=next(iter(y-x))
            return 13*d(a,b)+sum(d(a,t) for t in V if t not in y)
        z=next(iter(set(V)-x-y))
        return 13*(d(a,b)+d(a,c))+d(a,z)
    if x&y:
        a=next(iter(x&y)); b=next(iter(x-y)); c=next(iter(y-x))
        return 3*(d(a,b)+d(a,c))+9*d(b,c)
    return 6*sum(d(a,b) for a in x for b in y)

for T in [{0},{1},{2},{3},{0,1},{0,2},{0,3}]:
    p=cut(T)
    q={(x,y):extend28(p,x,y) for x,y in product(X,repeat=2)}
    assert all(q[x,y]>=0 and q[x,y]==q[y,x] for x,y in product(X,repeat=2))
    assert all(q[x,x]==0 for x in X)
    assert all(q[x,z]<=q[x,y]+q[y,z] for x,y,z in product(X,repeat=3))
    assert all(q[x,y]==28*p[tuple(sorted(x|y))] for x,y in combinations(X[:4],2))
    print("cut",sorted(T),"all 1000 ordered triangles verified")
p={e:1 for e in B}
for x,y in product(X,repeat=2):
    tv=sum(abs(Q(int(i in x),len(x))-Q(int(i in y),len(y))) for i in V)/2
    assert Q(extend28(p,x,y),28)<=Q(15,14)*tv
print("norm bound verified")
# Coefficients a,b,c,d,e,f,g,h,i,j,k,l,m,n,C,constant
rows=[
[-2,-2,-2,0,0,0,0,0,0,0,0,0,0,0,0,1],
[0,-1,-1,-1,-2,-1,0,0,0,0,0,0,0,0,0,1],
[0,-2,-2,0,-2,0,0,-2,0,0,0,0,0,0,0,1],
[-1,-2,0,0,2,1,0,0,0,0,0,0,-1,-2,0,0],
[0,-2,-2,0,2,0,0,2,0,0,0,0,0,-4,0,0],
[0,0,0,0,0,0,0,0,-2,-2,-2,-2,0,4,0,0],
[0,0,0,0,0,0,0,0,-4,0,0,-4,2,2,0,0],
[1,2,0,0,0,0,0,0,0,0,0,0,0,0,-Q(1,2),0],
[1,2,2,1,0,0,0,0,0,0,0,0,0,0,-Q(1,2),0],
[1,2,2,0,0,0,0,0,0,0,0,0,0,0,-Q(1,2),0],
[0,0,0,0,0,0,0,0,2,1,1,2,0,0,-Q(1,2),0]]
w=[8,4,3,4,3,4,2,4,4,12,8]
assert [sum(a*b for a,b in zip(w,col)) for col in zip(*rows)] == [0]*14+[-14,15]
print("exact dual certificate 15-14C <= 0 verified")
