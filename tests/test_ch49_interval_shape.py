import unittest
from fractions import Fraction as F
from itertools import combinations
from random import Random


def interval_feasible(x,y,e,k):
    lo=F(0); hi=None
    for j,i in combinations(range(len(x)),2):
        dx=x[i]-x[j];dy=y[i]-y[j]
        lo=max(lo,F(dy-2*e,dx))
        h=F(dy+2*e,dx)
        hi=h if hi is None else min(hi,h)
    if k:
        for i in range(0,len(x),2):
            slope=F(y[i+1]-y[i],x[i+1]-x[i]);lo=max(lo,slope-e);hi=min(hi,slope+e)
    return lo<hi


def envelope_min(x,y,k):
    lines=[(F(0),F(0))]
    for j,i in combinations(range(len(x)),2):
        a,b=F(x[j]-x[i],2),F(y[i]-y[j],2)
        lines.extend(((a,b),(-a,-b)))
    if k:
        for i in range(0,len(x),2):
            q=F(y[i+1]-y[i],x[i+1]-x[i]);lines.extend(((F(1),-q),(F(-1),q)))
    slopes={F(0)}
    for (a,b),(c,d) in combinations(lines,2):
        if a!=c:
            s=(d-b)/(a-c)
            if s>=0:slopes.add(s)
    return min(max(a*s+b for a,b in lines) for s in slopes)


class IntervalShape(unittest.TestCase):
    def test_exact_envelope(self):
        rng=Random(49);n=0
        for _ in range(240):
            m=rng.choice([1,2,3])
            x=tuple(sorted(rng.sample(range(0,21),2*m)))
            y=tuple(sorted(rng.sample(range(-10,21),2*m)))
            for k in (0,1):
                d=envelope_min(x,y,k)
                for e in [F(1,10),F(1,2),F(1),F(2),F(5),d]:
                    if e<=0: continue
                    self.assertEqual(interval_feasible(x,y,e,k),d<e,(x,y,e,k,d))
                    n+=1
        self.assertEqual(n,2726)

if __name__ == '__main__':
    unittest.main()
