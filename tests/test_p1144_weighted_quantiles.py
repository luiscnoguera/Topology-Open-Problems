import unittest
from fractions import Fraction as F
from itertools import combinations
from random import Random


def quantile(xs, ws, c):
    # Independent sorted cumulative-mass oracle.
    mass = F(0)
    for x, w in sorted(zip(xs, ws)):
        mass += w
        if mass >= c:
            return x
    raise AssertionError("threshold above total mass")


def lattice(xs, ws, c):
    # Exhaustive lattice expression, for small lists only.
    vals = []
    for n in range(1, len(xs)+1):
        for S in combinations(range(len(xs)), n):
            if sum(ws[i] for i in S) >= c:
                vals.append(max(xs[i] for i in S))
    return min(vals)


def ramp(s, h):
    return max(F(0), min(F(1), (s+h)/(2*h)))


def cdf(xs, ws, x, h, tau):
    # Baseline linear on the bounded test region [-3,3], strictly
    # increasing with rational tails onto (0,1).
    if x < -3:
        B = F(1, 8)/(1-3-x)
    elif x > 3:
        B = 1-F(1, 8)/(1+x-3)
    else:
        B = F(1, 2)+x/8
    return (1-tau)*sum(w*ramp(x-v,h) for v,w in zip(xs,ws))+tau*B


def smooth_floor(z, h):
    k = z.numerator//z.denominator
    frac = z-k
    if frac < h:
        return k-1+(frac+h)/(2*h)
    if frac > 1-h:
        return k+(frac-1+h)/(2*h)
    return F(k)


def periodic_cdf(xs, ws, x, h, tau):
    return (1-tau)*sum(w*smooth_floor(x-v,h) for v,w in zip(xs,ws))+tau*x


def inverse_linear(C, breaks, c):
    # Exact inverse on each affine segment; the caller provides a
    # finite bracket containing the requested label.
    b = sorted(set(breaks))
    lo,hi=0,len(b)-1
    assert C(b[lo]) <= c <= C(b[hi])
    while hi-lo>1:
        mid=(lo+hi)//2
        if C(b[mid])<=c:lo=mid
        else:hi=mid
    l,r=b[lo],b[hi];u,v=C(l),C(r)
    assert u<=c<=v and v>u
    return l+(r-l)*(c-u)/(v-u)


class WeightedQuantiles(unittest.TestCase):
    def test_lattice_oracle(self):
        rng = Random(1144)
        nchecks=0
        for n in range(2,8):
            for _ in range(35):
                ws0=[rng.randrange(1,8) for i in range(n)]
                ws=[F(w,sum(ws0)) for w in ws0]
                c=F(rng.randrange(1,31),31)
                p=[F(rng.randrange(-10,11),7) for i in range(n)]
                v=[x+F(rng.randrange(-3,4),100) for x in p]
                a=lattice(p,ws,c); b=lattice(v,ws,c)
                self.assertEqual(a,quantile(p,ws,c))
                self.assertEqual(b,quantile(v,ws,c))
                self.assertLessEqual(abs(a-b),max(abs(x-y) for x,y in zip(p,v)))
                nchecks+=1
        self.assertEqual(nchecks,210)
        print("weighted lattice nonexpansiveness:",nchecks)

    def test_linear_labels(self):
        a=F(1,4); h=a/4; tau=F(1,1000)
        checks=0
        # Unequal group sizes, neighboring parameter hats, paths
        # cross each other while the group weights are fixed in time.
        for p in [F(i,8) for i in range(9)]:
            m,n=41,35
            ws=[(1-p)/m]*m+[p/n]*n
            for t in [F(i,8) for i in range(9)]:
                xs=[F(i-20,10)+F((-1)**i,50)*t for i in range(m)]
                xs += [F(i-17,8)-F((-1)**i,50)*t+F(1,40) for i in range(n)]
                C=lambda x: cdf(xs,ws,x,h,tau)
                breaks=[F(-3),F(3)]+[x+d for x in xs for d in [-h,h]]
                for c in [F(i,20) for i in range(4,17)]:
                    x=inverse_linear(C,breaks,c)
                    self.assertEqual(C(x),c)
                    if abs(x)<=1:
                        q=quantile(xs,ws,c)
                        self.assertLessEqual(abs(x-q),2*a)
                        checks+=1
        self.assertGreater(checks,600)
        print("linear fixed-label inverse and brackets:",checks)

    def test_periodic_labels(self):
        a=F(1,12); h=a/4; tau=F(1,100000)
        checks=0; copies=0
        for p in [F(i,6) for i in range(7)]:
            m,n=25,29
            ws=[(1-p)/m]*m+[p/n]*n
            for t in [F(i,8) for i in range(9)]:
                xs=[F(i,m)+3*t+F((-1)**i,100)*t for i in range(m)]
                xs += [F(i,n)-2*t+F(i%3-1) for i in range(n)]
                C=lambda x: periodic_cdf(xs,ws,x,h,tau)
                breaks=[F(-10),F(10)]+[x+k+d for x in xs for k in range(-16,17)
                    for d in [-h,h] if -10<x+k+d<10]
                # Finite-copy oracle, with extra copies well outside
                # the bounded range used for all tested labels.
                N=16
                xx=[x+k for x in xs for k in range(-N,N+1)]
                ww=[w for w in ws for k in range(-N,N+1)]
                for c in [F(i,12) for i in range(12)]:
                    x=inverse_linear(C,breaks,c)
                    self.assertEqual(C(x),c)
                    self.assertEqual(C(x+1),c+1)
                    self.assertEqual(C(x-1),c-1)
                    q=quantile(xx,ww,c+N+1)
                    self.assertLessEqual(abs(x-q),2*a)
                    self.assertEqual(quantile(xx,ww,c+N+2),q+1)
                    checks+=1
                    # Compare exact cumulative offsets to copied
                    # weighted counting, independently of the inverse.
                    f=sum(w*((q-v).numerator//(q-v).denominator)
                          for v,w in zip(xs,ws))
                    counted=sum(w for v,w in zip(xx,ww) if v<=q)-(N+1)
                    self.assertEqual(f,counted);copies+=1
        self.assertEqual((checks,copies),(756,756))
        print("periodic fixed-label inverses and shifts:",checks,"copy counts:",copies)

if __name__=="__main__":unittest.main()
