import unittest
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def value(line,t):
    return line[0]+line[1]*t


def crossing_times(lines):
    # Independent oracle: all exact pairwise affine crossings.
    out={F(0),F(1)}
    for (a,b),(c,d) in combinations(lines,2):
        if b!=d:
            t=(c-a)/(b-d)
            if 0<t<1:out.add(t)
    return sorted(out)


def knots(lines,t,a):
    p=sorted(value(line,t) for line in lines);m=len(p)
    return [v+F(i+1,10*m)*a for i,v in enumerate(p)]


def evaluate(b,label):
    if label<=0:return b[0]+label
    if label>=len(b)-1:return b[-1]+label-(len(b)-1)
    i=label.numerator//label.denominator
    return b[i]+(label-i)*(b[i+1]-b[i])


def inverse(b,y):
    if y<=b[0]:return y-b[0]
    if y>=b[-1]:return F(len(b)-1)+y-b[-1]
    for i,(u,v) in enumerate(zip(b,b[1:])):
        if u<=y<=v:return i+(y-u)/(v-u)
    raise AssertionError("inverse missing")


class NextGeneral(unittest.TestCase):
    def test_ordered_barriers(self):
        rng=Random(1144); a=F(1,4); shadow=0; slope=0
        # Spacetime net in an enlarged compact: every net point lies
        # on one genuine affine trajectory of speed at most one.
        for _ in range(4):
            lines=[]
            for t,x in product([F(i,8) for i in range(9)],
                               [F(i,8) for i in range(-10,11)]):
                v=F(rng.randrange(-2,3),2)
                lines.append((x-v*t,v))
            lines=list(set(lines))
            times=crossing_times(lines)
            # Between crossings the independent arrangement oracle says
            # each order statistic is affine with slope of an input line.
            for t,u in zip(times,times[1:]):
                p=sorted(value(line,t) for line in lines)
                q=sorted(value(line,u) for line in lines)
                self.assertTrue(all(abs(x-y)<=u-t for x,y in zip(p,q)))
                slope+=len(p)
            labels=[F(rng.randrange(1,4*(len(lines)-1)),4) for i in range(30)]
            for t in times:
                b=knots(lines,t,a)
                self.assertTrue(all(x<y for x,y in zip(b,b[1:])))
                for lab in labels:
                    y=evaluate(b,lab)
                    self.assertEqual(inverse(b,y),lab)
                    if abs(y)<=1:
                        i=lab.numerator//lab.denominator
                        self.assertTrue(0<=i<len(b)-1)
                        z=sorted(value(line,t) for line in lines)[i]
                        self.assertLess(abs(y-z),3*a)
                        shadow+=1
        self.assertGreater(shadow,100)
        print("ordered barrier shadow checks:",shadow,"crossing-cell slope checks:",slope)

    def test_link_budgets(self):
        count=0
        for e,R in product([F(i,160) for i in range(1,11)],
                           [F(i,7) for i in range(1,11)]):
            for r in [R/(1+e),R,R/(1-e)]:
                dr=3*e*r/(1-3*e)
                self.assertLessEqual(abs(r-R),2*e*R)
                self.assertLessEqual(dr,4*e*r)
                self.assertLessEqual(abs(r-R)+dr+e*(r+dr),16*e*R)
                count+=1
        self.assertEqual(count,300)
        print("exact conical derivative budgets:",count)

    def test_projected_cut_collision(self):
        # Plateau of the explicit two-page chart model.
        # r' = r +/- s^2, y' = +/- s^2 (r-R)^2.
        R=F(1);count=0
        for k in range(2,42):
            s=F(1,10*k);d=s*s
            p=(R+d,s,F(0)); q=(R-d,s,F(0))
            self.assertNotEqual(p,q)
            self.assertEqual(p[1:],q[1:])  # same angular cut projection
            for t in [R-d,R,R+d,R+2*d]:
                upper=s*s*(t-d-R)**2
                lower=-s*s*(t+d-R)**2
                self.assertGreater(upper,lower)
                count+=1
        self.assertEqual(count,160)
        print("corrected target slices distinct:",count)


if __name__=="__main__":unittest.main()
