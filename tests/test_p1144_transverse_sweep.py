import unittest
from fractions import Fraction as F
from random import Random


def floor(x):
    return x.numerator//x.denominator


def below(x):
    return floor(x)-(x.denominator==1)


def cell(t,x,sign,v=F(2)):
    z=[p-v*t for p in x]
    return ((floor(t) if sign>0 else below(t)),*
            ((below(p) if sign>0 else floor(p)) for p in z))


def velocity(c,n):
    # Finite active spacetime cells; all other cells stationary.
    # Each coordinate depends on ALL indices (coupled), and large
    # negative velocities are allowed under the one-sided bound M=1.
    d=len(c)-1
    if not (0<=c[0]<3 and all(-5<=i<=4 for i in c[1:])):
        return (F(0),)*d
    seed=sum((i+7)*(j+2)**2 for j,i in enumerate(c))
    return tuple(F(1)-F((seed+(j+1)*sum(c)**2)% (n+3),2)
                 for j in range(d))


def evolve(t,x,end,n,v=F(2)):
    sign=1 if end>=t else -1
    pieces=[]
    while t!=end:
        c=cell(t,x,sign,v)
        u=velocity(c,n)
        z=[p-v*t for p in x]
        times=[abs(end-t), F(c[0]+1)-t if sign>0 else t-F(c[0])]
        times += [(p-F(k))/(v-w) if sign>0 else (F(k+1)-p)/(v-w)
                  for p,k,w in zip(z,c[1:],u)]
        dt=min(times)
        assert dt>0 and all(w<=1 for w in u)
        t1=t+sign*dt
        x1=tuple(p+sign*dt*w for p,w in zip(x,u))
        # Independent interior oracle: sample a midpoint, use the
        # ordinary grid floor (no boundary convention).
        mid=(t+t1)/2
        xm=[(p+q)/2 for p,q in zip(x,x1)]
        actual=(floor(mid),*(floor(p-v*mid) for p in xm))
        assert actual==c
        # Check the closed-cell margins at both endpoints.
        for tt,xx in [(t,x),(t1,x1)]:
            assert c[0]<=tt<=c[0]+1
            assert all(k<=p-v*tt<=k+1 for p,k in zip(xx,c[1:]))
        pieces.append((t,x,t1,x1,c))
        assert len(pieces)<2000
        t,x=t1,x1
    return x,pieces


class TransverseSweep(unittest.TestCase):
    def test_coupled_reversible_grid(self):
        rng=Random(1144)
        count=pieces=simultaneous=0
        for d in (2,3):
            for n in (1,4,20):
                for _ in range(40):
                    s=F(rng.randrange(-4,5),4)
                    t=s+F(rng.randrange(1,13),4)
                    x=tuple(F(rng.randrange(-6,7),3) for j in range(d))
                    y,P=evolve(s,x,t,n)
                    back,B=evolve(t,y,s,n)
                    self.assertEqual(back,x)
                    mid=(s+t)/2
                    a,_=evolve(s,x,mid,n)
                    b,_=evolve(mid,a,t,n)
                    self.assertEqual(b,y)
                    self.assertEqual(len({p[-1] for p in P}),len(P))
                    # All forward tilted coordinate increments have
                    # at least unit negative margin, even at large
                    # negative velocities in active cells.
                    for r,p,u,q,c in P:
                        self.assertTrue(all((b-2*u)-(a-2*r)<=-(u-r)
                                            for a,b in zip(p,q)))
                        z=[b-2*u for b in q]
                        if sum(w.denominator==1 for w in z)+(u.denominator==1)>1:
                            simultaneous+=1
                    count+=1;pieces+=len(P)
        self.assertEqual(count,240)
        self.assertGreater(simultaneous,0)
        print("transverse reversible coupled paths:",count,
              "pieces:",pieces,"simultaneous faces:",simultaneous)

    def test_stationary_simultaneous_corners(self):
        # Outside the active time range: both tilted spatial levels
        # are crossed at the same instant, sometimes also a time face.
        y,P=evolve(F(-2),(F(0),F(0)),F(-1),1)
        self.assertEqual(y,(F(0),F(0)))
        self.assertEqual(len(P),2)
        self.assertTrue(all(q==p for _,p,_,q,_ in P))
        back,_=evolve(F(-1),y,F(-2),1)
        self.assertEqual(back,y)

    def test_one_sided_ramp_clock_obstruction(self):
        # n=m^2 makes the exact ramp amplitude rational.
        for m in range(1,21):
            n=m*m
            durations=[F(k+1,n)-F(k,n) for k in range(n)]
            drops=[F(1,m) for k in range(n)]
            self.assertEqual(sum(durations),1)
            self.assertEqual(sum(drops),m)
            self.assertTrue(all(-a<=0 for a in drops))
        print("one-sided ramp disjoint-interval budgets:",20)


if __name__=="__main__":unittest.main()
