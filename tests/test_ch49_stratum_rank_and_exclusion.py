import unittest
from fractions import Fraction as F
from itertools import product
from random import Random


def rank(a):
    a=[list(map(F,row)) for row in a]
    i=0
    for j in range(len(a[0])):
        k=next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None:continue
        a[i],a[k]=a[k],a[i]
        p=a[i][j];a[i]=[v/p for v in a[i]]
        for k in range(i+1,len(a)):
            p=a[k][j];a[k]=[u-p*v for u,v in zip(a[k],a[i])]
        i+=1
        if i==len(a):break
    return i


def norm2(v):
    return sum(x*x for x in v)


def rotate(z,t):
    # Rational point of SO(2), parameter t=tan(angle/2).
    c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    x,y=z
    return c*x-s*y,s*x+c*y


def neg(z):return tuple(-x for x in z)
def distance2(a,b):return norm2([x-y for x,y in zip(a,b)])


def piecewise(x,knots,values):
    if x<=knots[0] or x>=knots[-1]:return x
    for a,b,c,d in zip(knots,knots[1:],values,values[1:]):
        if a<=x<=b:return c+(d-c)*(x-a)/(b-a)
    raise AssertionError("uncovered")


def window_map(w,t,x,inverse=False):
    a,b,l,r,shift=w
    mid=(l+r)/2
    u=shift*(max(a,min(b,t))-a)/(b-a)
    knots=(l,mid,r); values=(l,mid+u,r)
    return piecewise(x,values,knots) if inverse else piecewise(x,knots,values)


def global_map(windows,t,x,inverse=False):
    # Chronological products of the exact local increments.
    ends=sorted({v for w in windows for v in w[:2]}|{t})
    segments=[]
    for a,b in zip(ends,ends[1:]):
        if a>=t:break
        b=min(b,t)
        active=[w for w in windows if w[0]<=a and b<=w[1]]
        segments.append((a,b,active))
    if inverse:
        for a,b,active in reversed(segments):
            for w in reversed(active):
                x=window_map(w,a,window_map(w,b,x,True))
    else:
        for a,b,active in segments:
            for w in active:
                x=window_map(w,b,window_map(w,a,x,True))
    return x


class StratumRankAndExclusion(unittest.TestCase):
    def test_rank(self):
        rng=Random(1092);cases=0
        for m,n in [(1,3),(2,3),(2,5),(3,6),(4,7)]:
            for _ in range(40):
                a=[[F(i==j) if j<m else F(rng.randrange(-5,6),3)
                    for j in range(n)] for i in range(m)]
                b=[[v+F(rng.randrange(-4,5),16*m) if j<m else v+F(rng.randrange(-5,6),3)
                    for j,v in enumerate(row)] for i,row in enumerate(a)]
                # R is the coordinate inclusion; squared Frobenius norm
                # bounds the squared Euclidean operator norm of (B-A)R.
                self.assertLessEqual(sum((b[i][j]-a[i][j])**2
                                         for i in range(m) for j in range(m)),F(1,16))
                self.assertEqual(rank(b),m);cases+=1
        # Sharp obstruction at relative error one.
        self.assertEqual(rank([[0,0],[0,1]]),1)
        self.assertEqual(cases,200)
        print("exact perturbed-rank checks:",cases)

    def test_swapping_link_monodromy(self):
        # Discrete model of a two-sheeted link over a circle.
        # Follow a half-turn on the fiber; endpoints are opposite.
        qs=[rotate((F(1),F(0)),F(i,20)) for i in range(21)]
        qs += [rotate((F(0),F(1)),F(i,20)) for i in range(1,21)]
        self.assertEqual(qs[-1],neg(qs[0]))
        for k in range(-5,6):
            moved=[rotate(q,F(k,100)) for q in qs]
            for q,p in zip(qs,moved):
                self.assertLess(distance2(q,p),distance2(q,neg(p)))
            # The nearest-match permutation closes as a swap, not as two labels.
            self.assertEqual(moved[-1],neg(moved[0]))
        print("fiber monodromy checks:",len(qs)*11)

    def test_spatial_localization(self):
        # First two overlap in TIME but have disjoint spatial supports.
        # Third overlaps the first spatially but starts later.
        windows=[tuple(map(F,w)) for w in [(0,2,0,4,1),(1,3,6,10,-1),(F(5,2),4,0,4,-1)]]
        cases=0
        for w in windows:
            a,b,l,r,_=w
            for i,j in product(range(9),range(11)):
                t=a+(b-a)*F(i,8);x=l+(r-l)*F(j,10)
                label=global_map(windows,a,x,True)
                y=global_map(windows,t,label)
                self.assertEqual(y,window_map(w,t,x))
                self.assertEqual(global_map(windows,t,y,True),label)
                cases+=1
        self.assertEqual(cases,297)
        print("local flow agreement and inverse checks:",cases)

if __name__=="__main__":unittest.main()
