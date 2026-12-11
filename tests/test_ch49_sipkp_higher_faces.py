import unittest
from fractions import Fraction as F
from itertools import combinations
from random import Random
from test_ch49_sipkp import add, sub, scale, dot, norm2, collision


def solve_unique(A,b):
    """Exact rectangular linear system; return only unique consistent solutions."""
    if not A: return [] if not b else None
    n=len(A[0]); rows=[list(map(F,row))+[F(v)] for row,v in zip(A,b)]; i=0
    for j in range(n):
        k=next((k for k in range(i,len(rows)) if rows[k][j]),None)
        if k is None:return None
        rows[i],rows[k]=rows[k],rows[i]
        a=rows[i][j]; rows[i]=[x/a for x in rows[i]]
        for k in range(len(rows)):
            if k!=i and rows[k][j]:
                a=rows[k][j];rows[k]=[x-a*y for x,y in zip(rows[k],rows[i])]
        i+=1
    if any(row[-1] for row in rows[i:]):return None
    return [rows[k][-1] for k in range(n)]


def faces(maximal):
    return sorted({s for m in maximal for k in range(1,len(m)+1) for s in combinations(m,k)})


def pairs(fs):
    return ((a,b) for a,b in combinations(fs,2) if not set(a)&set(b))


def affine_gap(p,fs):
    candidates=[]
    for a,b in pairs(fs):
        x,y=p[a[0]],p[b[0]]; w=sub(x,y)
        vs=[sub(p[i],x) for i in a[1:]]+[sub(y,p[i]) for i in b[1:]]
        t=solve_unique([[dot(u,v) for v in vs] for u in vs],[-dot(u,w) for u in vs]) if vs else []
        if t is None:continue
        s,z=t[:len(a)-1],t[len(a)-1:]
        if min([F(0)]+t)<0 or sum(s)>1 or sum(z)>1:continue
        xx=x;yy=y
        for i,c in zip(a[1:],s):xx=add(xx,scale(c,sub(p[i],x)))
        for i,c in zip(b[1:],z):yy=add(yy,scale(c,sub(p[i],y)))
        candidates.append((norm2(sub(xx,yy)),a,b,xx,yy))
    return min(candidates)


def has_intersection(p,fs):
    # Independent intersection feasibility, not a distance computation.
    # Any feasible polytope has a basic solution on independent columns;
    # enumerate all support faces already present in fs.
    N=len(p[0])
    for a,b in pairs(fs):
        cols=[p[i]+(F(1),F(0)) for i in a]+[scale(-1,p[i])+(F(0),F(1)) for i in b]
        v=solve_unique(list(zip(*cols)),[F(0)]*N+[F(1),F(1)])
        if v is not None and all(x>=0 for x in v):return True
    return False


def run():
    rng=Random(10925); cases=safe=lip=0
    for maximal,n in [([(0,1,2)],3), ([(0,1,2,3)],4), ([(0,1,2),(2,3,4)],5), ([(0,1,2),(3,4,5)],6)]:
        fs=faces(maximal)
        for j in range(12):
            # A rational perturbation of the coordinate simplex.
            p=[tuple(F(4*(i==k+1))+F(rng.randrange(-3,4),16) for k in range(n-1)) for i in range(n)]
            assert not has_intersection(p,fs)
            d2,a,b,x,y=affine_gap(p,fs);assert d2>0
            q=collision(p,a,b,x,y)
            assert has_intersection(q,fs)
            assert max(norm2(sub(z,w)) for z,w in zip(p,q))==d2/4
            cases+=1
            step=F(1)
            while 4*(n-1)*step*step>=d2:step/=2
            for _ in range(3):
                u=[tuple(step*rng.randrange(-1,2) for k in range(n-1)) for i in range(n)]
                q=[add(z,w) for z,w in zip(p,u)];e2=max(map(norm2,u))
                assert e2<d2/4 and not has_intersection(q,fs);safe+=1
                for _ in range(12):
                    def pt():
                        m=rng.choice(fs); weights=[F(rng.randrange(1,7)) for i in m];s=sum(weights)
                        x=(F(0),)*(n-1);w=x
                        for i,c in zip(m,weights):x=add(x,scale(c/s,p[i]));w=add(w,scale(c/s,u[i]))
                        return x,w
                    x,w=pt();y,z=pt()
                    assert norm2(sub(w,z))*d2<=4*e2*norm2(sub(x,y));lip+=1
    print('Higher-dimensional exact oracle:',cases,'sharp collisions,',safe,'safe perturbations,',lip,'Lipschitz comparisons')
    return cases,safe,lip


class HigherFaces(unittest.TestCase):
    def test_active_face_oracle(self):
        self.assertEqual(run(),(48,144,1728))


if __name__=='__main__':unittest.main()
