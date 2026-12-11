import unittest
from fractions import Fraction as F
from itertools import product
from random import Random
from test_ch49_fixed_data import interval_shape, dist_union, cloud_union_gap


def cluster_hulls(p, delta):
    p=sorted(set(p)); groups=[[p[0]]]
    for q in p[1:]:
        if q-groups[-1][-1]>2*delta: groups.append([])
        groups[-1].append(q)
    return tuple((g[0],g[-1]) for g in groups)


class NestedAcquisition(unittest.TestCase):
    def test_nested_all_format_obstruction(self):
        a,b=F(1,100),F(1,2); accepted=[]; low=good=pairs=0
        shrunk=[]; previous=None
        for n in range(10):
            e=F(1,10000*10**n); sign=(-1)**n; d=F(18,5)*e
            A,B=sorted((a+sign*d,a-sign*d/10))
            if previous is not None:
                self.assertLessEqual(previous[0],A); self.assertLessEqual(B,previous[1])
            previous=(A,B)
            targets=[(F(0),A+(B-A)*F(j,4),b,F(1)) for j in range(5)]
            row=[]
            for L in map(F,(1,10,100,180,200,500,1000)):
                for i,j in product((161,162,163),(-1,0,1)):
                    x=(F(0),L*(a+sign*e*F(i,100)),L*(b+e*F(j,100)),L)
                    ok=all(interval_shape(x,y,e,1) for y in targets)
                    if L<=100: self.assertFalse(ok); low+=1
                    if ok: row.append(x);good+=1
            self.assertTrue(row);accepted.append(row)
            L=F(1000);mid=(A+B)/2
            x=(F(0),L*mid,L*b,L)
            self.assertTrue(all(interval_shape(x,y,e,1) for y in targets))
            L=e/4;x=(F(0),L*mid,L*b,L)
            self.assertTrue(all(interval_shape(x,y,e,0) for y in targets));shrunk.append(x)
        for n in range(9):
            E=F(11,10)*F(1,10000*10**n)
            for x,y in product(accepted[n],accepted[n+1]):
                self.assertFalse(interval_shape(x,y,E,0));self.assertFalse(interval_shape(y,x,E,0));pairs+=2
            self.assertTrue(interval_shape(shrunk[n],shrunk[n+1],E,0))
            self.assertTrue(interval_shape(shrunk[n+1],shrunk[n],E,0))
        print('nested low-scale rejections:',low,'accepted:',good,'ordered pair rejections:',pairs,'shrinking pair successes:',18)

    def test_cluster_renderer(self):
        rng=Random(499);checked=0
        for _ in range(60):
            points=tuple(F(x,20) for x in sorted(rng.sample(range(-19,20),6)))
            m=tuple(zip(points[::2],points[1::2])); lam=min(y-x for x,y in zip(points,points[1:]))
            delta=lam/8; h=delta/2
            grid=[-1+i*h for i in range(int(2/h)+1)]+[F(1)]
            p=sorted(set(q for q in grid if dist_union(q,m)+rng.choice((-delta/4,F(0),delta/4))<=delta/2))
            self.assertLessEqual(cloud_union_gap(p,m),delta)
            hulls=cluster_hulls(p,delta)
            self.assertEqual(len(hulls),len(m))
            for (a,b),(c,d) in zip(hulls,m):
                self.assertLessEqual(abs(a-c),delta);self.assertLessEqual(abs(b-d),delta)
            x=tuple(z for i in hulls for z in i)
            self.assertTrue(interval_shape(x,points,4*delta/lam+delta,1))
            self.assertTrue(interval_shape(points,x,4*delta/lam+delta,1));checked+=1
        self.assertEqual(checked,60)
        print('cluster renderers:',checked)

if __name__=='__main__': unittest.main()
