import unittest
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random


def normalized(x):
    return tuple((a-x[0])/(x[-1]-x[0]) for a in x)


def signature(x):
    z=normalized(x)
    return min(z,tuple(1-a for a in reversed(z)))


def similarity_by_bijections(x,y):
    if len(x)!=len(y): return False
    for z in permutations(y):
        # Determine the affine map from the first two matched points.
        s=(z[1]-z[0])/(x[1]-x[0]); t=z[0]-s*x[0]
        if s and all(s*a+t==b for a,b in zip(x,z)): return True
    return False


def hausdorff(x,y):
    return max(max(min(abs(a-b) for b in y) for a in x),
               max(min(abs(a-b) for a in x) for b in y))


def rigid_gap(x,y):
    # Independent exact 1D Hausdorff minimization: every breakpoint of the
    # max/min envelope of |t-(x_i-y_j)| is an offset or an offset midpoint.
    x=normalized(x); y=normalized(y); best=None
    for z in (y,tuple(-a for a in y)):
        offsets=set(a-b for a,b in product(x,z))
        breaks=offsets|{(a+b)/2 for a,b in combinations(offsets,2)}
        d=min(hausdorff(x,tuple(b+t for b in z)) for t in breaks)
        best=d if best is None else min(best,d)
    return best


def interval_shape(x,y,e,k):
    # Exact slope interval feasibility after eliminating translation.
    # This does not use the scale-forcing or alternating-gap inequalities.
    for z in (x,tuple(x[-1]+x[0]-a for a in reversed(x))):
        lo=F(0); hi=None
        for i,j in combinations(range(len(z)),2):
            dx=z[j]-z[i];dy=y[j]-y[i]
            lo=max(lo,(dy-2*e)/dx)
            h=(dy+2*e)/dx; hi=h if hi is None else min(hi,h)
        if k:
            for i in range(0,len(z),2):
                slope=(y[i+1]-y[i])/(z[i+1]-z[i])
                lo=max(lo,slope-e);hi=min(hi,slope+e)
        if lo<hi:return True
    return False


def dist_union(q,m):
    return min(max(F(0),a-q,q-b) for a,b in m)


def cloud_union_gap(p,m):
    forward=max(dist_union(q,m) for q in p)
    extrema=[x for a,b in m for x in (a,b)]
    extrema.extend(z for x,y in zip(p,p[1:]) for z in [(x+y)/2]
                   if any(a<=z<=b for a,b in m))
    reverse=max(min(abs(z-q) for q in p) for z in extrema)
    return max(forward,reverse)


class FixedData(unittest.TestCase):
    def test_similarity_signatures_and_gap(self):
        rng=Random(49); n=0
        for i in range(200):
            size=rng.choice((3,4,5))
            x=tuple(map(F,sorted(rng.sample(range(-10,11),size))))
            if i%2:
                s=F(rng.choice((-3,-2,1,2)),rng.choice((1,2,3)))
                y=tuple(sorted(s*a+F(7,3) for a in x))
            else:
                y=tuple(map(F,sorted(rng.sample(range(-10,11),size))))
            answer=similarity_by_bijections(x,y)
            self.assertEqual(signature(x)==signature(y),answer)
            self.assertEqual(rigid_gap(x,y)==0,answer)
            n+=1
        self.assertEqual(n,200)
        self.assertEqual(rigid_gap(tuple(map(F,(0,1,4))),(F(0),F(2),F(5))),F(3,40))
        print('exact similarity/gap cases:',n)

    def test_quantitative_common_bound(self):
        rng=Random(490); n=0
        for _ in range(120):
            x=tuple(map(F,sorted(rng.sample(range(-12,13),4))))
            e=F(1,10)
            y=tuple(2*a+F(rng.randint(-9,9),100) for a in x)
            z=tuple(sorted(-3*a+F(rng.randint(-9,9),100)+5 for a in x))
            a=y[-1]-y[0];b=z[-1]-z[0]
            self.assertLessEqual(rigid_gap(y,z)*a*b,3*e*(a+b))
            n+=1
        self.assertEqual(n,120)
        print('common normalized bound cases:',n)

    def test_positive_order_unrestricted_scale(self):
        a=F(1,100); b=F(1,2); truth=(F(0),a,b,F(1))
        accepted=[]; low=0; good=0; pairs=0
        for n in range(12):
            e=F(1,10000*2**n); sign=(-1)**n; d=F(19,5)*e
            target=(F(0),a+sign*d,b,F(1))
            # Include representative scales and perturb both interior endpoints.
            row=[]
            for L in map(F,(1,10,100,180,200,500,1000)):
                for i,j in product((181,190,199),(-100,0,100)):
                    u=a+sign*e*F(i,100);v=b+e*F(j,100)
                    x=(F(0),L*u,L*v,L)
                    ok=interval_shape(x,truth,e,1) and interval_shape(x,target,e,1)
                    if L<=100:
                        self.assertFalse(ok); low+=1
                    if ok:row.append(x);good+=1
            midpoint=(F(0),1000*(a+sign*d/2),1000*b,F(1000))
            self.assertTrue(interval_shape(midpoint,truth,e,1))
            self.assertTrue(interval_shape(midpoint,target,e,1))
            self.assertTrue(row)
            accepted.append(row)
        for n in range(11):
            E=F(11,10)*F(1,10000*2**n)
            for x,y in product(accepted[n],accepted[n+1]):
                self.assertFalse(interval_shape(x,y,E,0))
                self.assertFalse(interval_shape(y,x,E,0));pairs+=2
        print('low-scale rejections:',low,'accepted witnesses:',good,'pair rejections:',pairs)

    def test_certified_distance_grid(self):
        rng=Random(51); n=0
        for j in range(80):
            a,b,c,d=sorted(rng.sample(range(-19,20),4))
            m=((F(a,20),F(b,20)),(F(c,20),F(d,20)))
            delta=F(1,2**rng.randrange(2,6)); h=delta/2
            grid=[-1+i*h for i in range(int(2/h)+1)]
            p=[q for q in grid if dist_union(q,m)+rng.choice((-delta/4,F(0),delta/4))<=delta/2]
            self.assertTrue(p)
            self.assertLessEqual(cloud_union_gap(p,m),delta)
            n+=1
        self.assertEqual(n,80)
        print('certified cloud checks:',n)

if __name__=='__main__':unittest.main()
