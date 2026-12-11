import unittest
from fractions import Fraction as F
from itertools import product
from random import Random


CENTERS = ((F(-1), F(0)), (F(0), F(0)), (F(1), F(0)))


def distance(p, q):
    return max(abs(a-b) for a,b in zip(p,q))


def weights(p):
    v = [max(F(0), min(F(1), 2-distance(p,c))) for c in CENTERS]
    v = [1-max(v)] + v
    return tuple(w/sum(v) for w in v)


def flow(i, duration, p):
    x,y = p
    z = duration/1000
    if i==0:return p
    if i==1:return (x+z*(1+y),y)
    if i==2:return (x,y+z*(1+x))
    return (x-z,y+z/2)


def matrix(i, duration):
    # Independently represent the noncommuting shears by affine matrices.
    z=duration/1000
    if i==0:return ((1,0,0),(0,1,0),(0,0,1))
    if i==1:return ((1,z,z),(0,1,0),(0,0,1))
    if i==2:return ((1,0,0),(z,1,z),(0,0,1))
    return ((1,0,-z),(0,1,z/2),(0,0,1))


def affine_apply(M, p):
    return tuple(sum(a*b for a,b in zip(row,p)) for row in M)


def cuts(p, s, b):
    out=[s]
    for w in weights(p):out.append(out[-1]+(b-s)*w)
    assert out[-1]==b
    return out


def path(p,s,b,t):
    q=p
    C=cuts(p,s,b)
    for i,(l,r) in enumerate(zip(C,C[1:])):
        if t>=r:q=flow(i,r-l,q)
        else:return flow(i,max(F(0),t-l),q)
    return q


def matrix_oracle(p,s,b,t):
    q=(*p,F(1));C=cuts(p,s,b)
    for i,(l,r) in enumerate(zip(C,C[1:])):
        q=affine_apply(matrix(i,max(F(0),min(t,r)-l)),q)
    assert q[2]==1
    return q[:2]


def zigzag(n):
    return [F(0)] + [F((-1)**i,n) for i in range(2*n*n)] + [F(0)]


def stopped_path(x,t):
    sigma=max(F(0),min(F(1),1-4*x))
    return x+min(t,sigma)


def signed_area2(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def piecewise_value(knots, values, t):
    if t==knots[-1]:return values[-1]
    for i,(a,b) in enumerate(zip(knots,knots[1:])):
        if a<=t<b:return values[i]+(t-a)*(values[i+1]-values[i])/(b-a)
    raise AssertionError('outside domain')


class PathSplicing(unittest.TestCase):
    def test_fixed_slots_and_triples(self):
        b=F(1,5);count=triple=zero=0
        for x,y in product(range(-12,13),range(-8,9)):
            p=(F(x,4),F(y,4));w=weights(p)
            self.assertEqual(sum(w),1)
            self.assertTrue(all(v>=0 for v in w))
            if all(v>0 for v in w[1:]):triple+=1
            if distance(p,CENTERS[0])<=F(1,2):self.assertEqual(w[0],0)
            if all(distance(p,c)>=2 for c in CENTERS):self.assertEqual(w[0],1)
            for s in (F(0),F(1,20),F(1,10),b):
                C=cuts(p,s,b);q=p
                self.assertEqual(path(p,s,b,s),p)
                for i,(l,r) in enumerate(zip(C,C[1:])):
                    self.assertLessEqual(l,r)
                    if l==r:zero+=1
                    q1=flow(i,r-l,q)
                    self.assertLessEqual(distance(q,q1),F(1,400))
                    if i>0 and l<r:
                        self.assertLess(distance(q,CENTERS[i-1]),F(201,100))
                        self.assertLess(distance(q1,CENTERS[i-1]),F(201,100))
                    for t in (l,(l+r)/2,r):
                        self.assertEqual(path(p,s,b,t),matrix_oracle(p,s,b,t))
                        self.assertLessEqual(distance(path(p,s,b,t),p),F(1,100))
                        count+=1
                    self.assertEqual(path(p,s,b,r),q1)
                    q=q1
        self.assertGreater(triple,0);self.assertGreater(zero,0)
        print('fixed-slot affine oracle:',count,'triple-active labels:',triple,'zero slots:',zero)

    def test_all_schedule_variation_samples(self):
        rng=Random(1144);checks=0
        for n in range(1,21):
            v=list(reversed(zigzag(n)))
            drop=sum(max(F(0),a-b) for a,b in zip(v,v[1:]))
            self.assertEqual(drop,2*n)
            for _ in range(10):
                lengths=[rng.randrange(1,100) for _ in range(len(v)-1)]
                xs=[F(0)]
                for length in lengths:xs.append(xs[-1]+F(length,sum(lengths)))
                self.assertEqual(xs[-1],1)
                # Every tested set of ordered hits contradicts monotonicity.
                y=[a+b for a,b in zip(xs,v)]
                self.assertTrue(any(a>b for a,b in zip(y,y[1:])))
                self.assertEqual((y[0],y[-1]),(0,1))
                checks+=1
        self.assertEqual(checks,200)
        print('excess-variation schedules:',checks)

    def test_fold_and_gluing(self):
        x,y=F(0),F(1,4);t=F(1,4)
        self.assertEqual(stopped_path(x,t),stopped_path(y,t))
        self.assertNotEqual(stopped_path(x,F(1)),stopped_path(y,F(1)))
        a,b,c=(F(1,16),F(0)),(F(1,8),F(0)),(F(1,16),F(1,16))
        A,B,C=[(stopped_path(p[0],F(1)),p[1]) for p in (a,b,c)]
        self.assertEqual(signed_area2(A,B,C),-3*signed_area2(a,b,c))
        print('collision with distinct suffixes and negative local orientation: verified')

    def test_prefix_tail_family(self):
        rng=Random(513);checks=0
        knots=[F(i,8) for i in range(9)]
        cut_grid=[F(i,16) for i in range(17)]
        tail_velocity=F(1,2)
        for _ in range(20):
            vals=[F(0)]
            for i in range(8):vals.append(vals[-1]+F(rng.randrange(-4,5),32))
            g=lambda t:piecewise_value(knots,vals,t)
            def splice(t,s):return g(t) if t<=s else g(s)+tail_velocity*(t-s)
            for s in cut_grid:
                self.assertEqual(splice(s,s),g(s))
                self.assertEqual(splice(F(0),s),0)
                for t in cut_grid:
                    self.assertEqual(splice(t,F(1)),g(t))
                    self.assertEqual(splice(t,F(0)),tail_velocity*t)
                    s1=min(F(1),s+F(1,64))
                    self.assertLessEqual(abs(splice(t,s)-splice(t,s1)),2*(s1-s))
                    checks+=1
        self.assertEqual(checks,5780)
        print('prefix-tail continuity and endpoint identities:',checks)


if __name__=='__main__':unittest.main()
