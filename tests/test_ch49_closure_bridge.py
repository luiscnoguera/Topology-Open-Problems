import unittest
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def point_shape(source, target, e):
    # Existential positive slope and translation; eliminate translation by
    # intersecting open slope intervals. Reflect source for reverse order.
    for x in (source, tuple(-z for z in reversed(source))):
        lo, hi = F(0), None
        for i,j in combinations(range(len(x)),2):
            dx=x[j]-x[i]; dy=target[j]-target[i]
            lo=max(lo,(dy-2*e)/dx)
            h=(dy+2*e)/dx; hi=h if hi is None else min(hi,h)
        if lo<hi:return True
    return False


def poly_mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return r


def evaluate(p,x):
    y=F(0)
    for a in reversed(p):y=y*x+a
    return y


def vandermonde_solve(nodes,values):
    # Independent interpolation via Gaussian elimination, not Lagrange.
    n=len(nodes)
    a=[[x**j for j in range(n)]+[v] for x,v in zip(nodes,values)]
    for j in range(n):
        p=next(i for i in range(j,n) if a[i][j])
        a[j],a[p]=a[p],a[j]
        s=a[j][j];a[j]=[x/s for x in a[j]]
        for i in range(n):
            if i!=j:
                s=a[i][j];a[i]=[x-s*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]


def regularize(points):
    n=len(points[0]);m=len(points)
    for t in range((n-1)*m*(m-1)//2+1):
        v=tuple(t**j for j in range(n))
        nodes=[sum(a*b for a,b in zip(v,p)) for p in points]
        if len(set(nodes))==m:break
    else:raise AssertionError("no separating direction")
    p=[F(1)]
    for x in nodes:p=poly_mul(p,[-x,F(1)])
    polys=[]
    for j in range(1,n):
        q=[F(0)]*m
        for i,x in enumerate(nodes):
            basis=[F(1)]; den=F(1)
            for l,y in enumerate(nodes):
                if l!=i:
                    basis=poly_mul(basis,[-y,F(1)]);den*=x-y
            q=[a+points[i][j]*b/den for a,b in zip(q,basis)]
        polys.append(q)
    return t,nodes,p,polys


class ClosureBridge(unittest.TestCase):
    def test_catalog(self):
        rng=Random(53); checked=0
        for _ in range(60):
            b=F(rng.randrange(15,40),100)
            truth=(F(0),b,F(1))
            def triple(a,s,t):return (t,t+s*a,t+s)
            # Put nonsimilar shapes first; exact similar representatives last.
            params=[F(i,100) for i in range(10,46) if F(i,100)!=b]
            rng.shuffle(params)
            catalog=[triple(a,F(rng.randrange(1,6)),F(3)) for a in params[:6]]
            catalog += [triple(b,F(5),F(-1)),triple(1-b,F(2),F(7))]
            for j in range(1,12):
                e=F(1,2**j)
                d=min(e/4,F(1,100))
                candidates=[truth,(F(0),b+d,F(1)),(F(0),b-d,F(1))]
                # Exact known normalized mismatch is a separate oracle for triples.
                flags=[]
                for v in catalog:
                    a=(v[1]-v[0])/(v[-1]-v[0]);a=min(a,1-a)
                    expected=all(abs(a-y[1])/2<e for y in candidates)
                    actual=all(point_shape(v,y,e) for y in candidates)
                    self.assertEqual(expected,actual);flags.append(actual);checked+=1
                self.assertTrue(any(flags))
                if e<=F(1,200):
                    self.assertGreaterEqual(flags.index(True),6)
        self.assertEqual(checked,5280)

    def test_regularize(self):
        rng=Random(49); systems=0; interpolation=0
        for n,m in product(range(1,5),range(1,6)):
            for _ in range(10):
                points=set()
                while len(points)<m:points.add(tuple(F(rng.randrange(-4,5),3) for _ in range(n)))
                points=sorted(points)
                t,nodes,p,polys=regularize(points)
                self.assertEqual(len(set(nodes)),m)
                dp=[i*p[i] for i in range(1,len(p))]
                for i,x in enumerate(nodes):
                    self.assertEqual(evaluate(p,x),0)
                    self.assertNotEqual(evaluate(dp,x),0)
                    value=F(1)
                    for j,y in enumerate(nodes):
                        if i!=j:value*=x-y
                    self.assertEqual(evaluate(dp,x),value)
                    reconstructed=[evaluate(q,x) for q in polys]
                    first=x-sum(F(t**j)*z for j,z in enumerate(reconstructed,1))
                    self.assertEqual((first,*reconstructed),points[i])
                for j,q in enumerate(polys,1):
                    self.assertEqual(q,vandermonde_solve(nodes,[p[j] for p in points]))
                    interpolation+=1
                systems+=1
        self.assertEqual(systems,200)
        self.assertEqual(interpolation,300)
        print("catalog comparisons: 5280; regular systems:",systems,"independent interpolation solves:",interpolation)

if __name__=="__main__":unittest.main()
