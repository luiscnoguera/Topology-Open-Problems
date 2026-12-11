import unittest
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(c,a): return tuple(c*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def norm2(a): return dot(a,a)
def clamp(x): return max(F(0),min(F(1),x))
def lerp(a,b,t): return add(a,scale(t,sub(b,a)))


def segment_min(a,b,c,d):
    # Exact convex quadratic minimum on the parameter square, including
    # degenerate segments (vertices). Enumerate all boundary minima.
    u,v,w=sub(b,a),sub(d,c),sub(a,c)
    U,V,W=norm2(u),norm2(v),dot(u,v)
    S,T=dot(u,w),dot(v,w)
    candidates=[]
    for s in (F(0),F(1)):
        candidates.append((s,clamp((T+s*W)/V) if V else F(0)))
    for t in (F(0),F(1)):
        candidates.append((clamp((t*W-S)/U) if U else F(0),t))
    det=U*V-W*W
    if det>0:
        s=(W*T-V*S)/det;t=(U*T-W*S)/det
        if 0<=s<=1 and 0<=t<=1:candidates.append((s,t))
    return min((norm2(sub(p,q)),p,q) for s,t in candidates
               for p,q in [(lerp(a,b,s),lerp(c,d,t))])


def point_on(p,a,b):
    u=sub(b,a); w=sub(p,a); U=norm2(u)
    if not U:return p==a
    t=dot(w,u)/U
    return 0<=t<=1 and add(a,scale(t,u))==p


def intersects(a,b,c,d):
    # Independent feasibility test by exact line equations, not distances.
    u,v,w=sub(b,a),sub(d,c),sub(c,a)
    for i,j in combinations(range(len(a)),2):
        det=u[j]*v[i]-u[i]*v[j]
        if det:
            s=(w[j]*v[i]-w[i]*v[j])/det
            t=(u[i]*w[j]-u[j]*w[i])/det
            return 0<=s<=1 and 0<=t<=1 and lerp(a,b,s)==lerp(c,d,t)
    return any(point_on(p,x,y) for p,x,y in ((a,c,d),(b,c,d),(c,a,b),(d,a,b)))


def graph_embedded(p,edges):
    if len(set(p))!=len(p):return False
    for i,x in enumerate(p):
        for a,b in edges:
            if i not in (a,b) and point_on(x,p[a],p[b]):return False
    for (a,b),(c,d) in combinations(edges,2):
        if not {a,b}&{c,d} and intersects(p[a],p[b],p[c],p[d]):return False
    return True


def face_gap(p,edges):
    faces=[(i,) for i in range(len(p))]+list(edges)
    rows=[]
    for a,b in combinations(faces,2):
        if set(a)&set(b):continue
        q,x,y=segment_min(p[a[0]],p[a[-1]],p[b[0]],p[b[-1]])
        rows.append((q,a,b,x,y))
    return min(rows)


def collision(p,a,b,x,y):
    d=scale(F(1,2),sub(y,x))
    return [add(z,d) if i in a else sub(z,d) if i in b else z for i,z in enumerate(p)]


def crossing_diagram(p):
    crossings=[]; n=len(p)
    for i,j in combinations(range(n),2):
        if len({i,(i+1)%n,j,(j+1)%n})!=4:continue
        a,b,c,d=p[i],p[(i+1)%n],p[j],p[(j+1)%n]
        u,v,w=sub(b,a),sub(d,c),sub(c,a)
        det=u[1]*v[0]-u[0]*v[1]
        if not det:continue
        s=(w[1]*v[0]-w[0]*v[1])/det
        t=(u[0]*w[1]-u[1]*w[0])/det
        if 0<s<1 and 0<t<1:
            zi,zj=lerp(a,b,s)[2],lerp(c,d,t)[2]
            assert zi!=zj
            crossings.append((i+s,j+t) if zi<zj else (j+t,i+s))
    return crossings


def coloring_count(crossings):
    under=sorted(x for x,y in crossings);n=len(under)
    def arc_at(x):return (sum(z<=x for z in under)-1)%n
    rows=[(arc_at(x)-1,arc_at(x),arc_at(y)) for x,y in crossings]
    return sum(all((c[i]+c[j]-2*c[k])%3==0 for i,j,k in rows)
               for c in product(range(3),repeat=n))


class SIPKP(unittest.TestCase):
    def test_radial_and_shell_bounds(self):
        count=0
        for n,t in product(range(1,31),[F(i,7) for i in range(-21,22)]):
            L=2*n+1;D=1+t*t
            u=((1-t*t)/D,2*t/D,F(0))
            du=(-4*t/(D*D),2*(1-t*t)/(D*D),F(0))
            v=add(u,scale(F(1,L),du))
            self.assertEqual(norm2(u),1);self.assertEqual(dot(u,du),0)
            self.assertEqual(dot(u,v),1)
            self.assertEqual(norm2(v)-1,norm2(du)/(L*L))
            self.assertLessEqual(norm2(sub(v,u)),F(4,L*L));count+=1
        rng=Random(1092); shells=0
        for _ in range(300):
            lo=F(rng.randrange(1,20),100);hi=lo+F(rng.randrange(1,30),100)
            a=(F(1,2)+F(rng.randrange(-5,6),50),F(rng.randrange(-5,6),50),F(rng.randrange(-5,6),50))
            self.assertLess(norm2(sub(a,(F(1,2),F(0),F(0)))),F(1,16))
            b=add((lo,F(0),F(0)),scale(hi-lo,a))
            self.assertGreater(b[0],lo);self.assertLess(norm2(b),hi*hi);shells+=1
        self.assertEqual(count,1290);self.assertEqual(shells,300)
        print('radial tangent identities:',count,'strict shell checks:',shells)

    def test_trefoil_diagram(self):
        p=[tuple(map(F,x)) for x in [(2488,456,148),(622,1745,530),(-952,1120,-148),(-2112,-387,-530),(-849,-2383,148),(1200,-1411,530),(1446,265,-148),(721,2023,-530),(-1639,1927,148),(-1822,-334,530),(-494,-1385,-148),(1391,-1636,-530)]]
        edges=[(i,(i+1)%len(p)) for i in range(len(p))]
        self.assertTrue(graph_embedded(p,edges))
        crossings=crossing_diagram(p)
        self.assertEqual(len(crossings),3)
        self.assertEqual(coloring_count(crossings),9)
        print('rational knot diagram:',len(crossings),'crossings, 9 Fox colorings')

    def test_sharp_graph_radius(self):
        rng=Random(55); checked=0; safe=0; lip=0
        for n in range(3,8):
            for _ in range(20):
                # Moment-curve points guarantee pairwise disjoint nonincident
                # straight edges in R3; independent oracle checks this.
                ts=sorted(rng.sample(range(-12,13),n))
                p=[(F(t),F(t*t,5),F(t*t*t,30)) for t in ts]
                edges=[(i,(i+1)%n) for i in range(n)]
                self.assertTrue(graph_embedded(p,edges))
                d2,a,b,x,y=face_gap(p,edges);self.assertGreater(d2,0)
                q=collision(p,a,b,x,y)
                self.assertEqual(max(norm2(sub(z,w)) for z,w in zip(p,q)),d2/4)
                self.assertFalse(graph_embedded(q,edges));checked+=1
                step=F(1)
                while 12*step*step>=d2:step/=2
                for _ in range(4):
                    u=[tuple(step*rng.randrange(-1,2) for _ in range(3)) for x in p]
                    q=[add(x,w) for x,w in zip(p,u)]
                    e2=max(map(norm2,u));self.assertLess(e2,d2/4)
                    self.assertTrue(graph_embedded(q,edges));safe+=1
                    for _ in range(10):
                        i,j=rng.choice(edges);k,l=rng.choice(edges)
                        s,t=F(rng.randrange(11),10),F(rng.randrange(11),10)
                        x,y=lerp(p[i],p[j],s),lerp(p[k],p[l],t)
                        w,z=lerp(u[i],u[j],s),lerp(u[k],u[l],t)
                        self.assertLessEqual(norm2(sub(w,z))*d2,4*e2*norm2(sub(x,y)));lip+=1
        self.assertEqual((checked,safe,lip),(100,400,4000))
        print('sharp collisions:',checked,'safe perturbations:',safe,'Lipschitz checks:',lip)

    def test_triangle_altitude_not_vertex_distance(self):
        p=[(F(-1),F(0)),(F(1),F(0)),(F(0),F(1,10))]
        edges=[(0,1),(1,2),(2,0)]
        d2,a,b,x,y=face_gap(p,edges)
        self.assertEqual(d2,F(1,100))
        q=collision(p,a,b,x,y)
        u,v=sub(q[1],q[0]),sub(q[2],q[0])
        self.assertEqual(u[0]*v[1]-u[1]*v[0],0)
        self.assertEqual(max(norm2(sub(z,w)) for z,w in zip(p,q)),F(1,400))

if __name__=='__main__':unittest.main()
