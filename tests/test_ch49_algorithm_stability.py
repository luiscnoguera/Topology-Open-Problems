import unittest
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"experiments"))
from ch49_interval_mesh import reconstruct


def independent_clusters(points,d):
    # Connected components of the threshold graph, not sorted adjacent gaps.
    p=list(set(points)); todo=set(range(len(p))); result=[]
    while todo:
        group={todo.pop()}; front=list(group)
        while front:
            i=front.pop()
            new={j for j in todo if abs(p[i]-p[j])<=2*d}
            todo-=new;group|=new;front.extend(new)
        result.append((min(p[i] for i in group),max(p[i] for i in group)))
    return sorted(result)


def hausdorff_to_intervals(p,intervals):
    # Exact max over points, interval endpoints and Voronoi breakpoints.
    p=sorted(set(p))
    a=max(min(max(F(0),l-x,x-r) for l,r in intervals) for x in p)
    candidates=[x for l,r in intervals for x in (l,r)]
    candidates.extend((x+y)/2 for x,y in zip(p,p[1:])
                      if any(l<=(x+y)/2<=r for l,r in intervals))
    return max(a,max(min(abs(x-y) for y in p) for x in candidates))


def endpoint_shape(mesh,truth,e,k=1):
    # Independent exact feasibility of comparison slope/translation.
    if len(mesh)!=len(truth):return False
    x=[(a[0],a[-1]) for a in mesh]
    for oriented in (x,[(-b,-a) for a,b in reversed(x)]):
        if any((a==b)!=(c==d) for (a,b),(c,d) in zip(oriented,truth)):
            continue
        pts=list(zip([v for ab in oriented for v in ab],
                     [v for ab in truth for v in ab]))
        lo=F(0);hi=None;ok=True
        for (a,c),(b,d) in combinations(pts,2):
            if a==b:
                if abs(c-d)>=2*e:ok=False
            else:
                lo=max(lo,(d-c-2*e)/(b-a))
                u=(d-c+2*e)/(b-a);hi=u if hi is None else min(hi,u)
        if k:
            for (a,b),(c,d) in zip(oriented,truth):
                if b>a:
                    slope=(d-c)/(b-a);lo=max(lo,slope-e)
                    u=slope+e;hi=u if hi is None else min(hi,u)
        if ok and (hi is None or lo<hi):return True
    return False


class AlgorithmStability(unittest.TestCase):
    def test_exact_radius(self):
        p=[F(i,4) for i in range(5)]+[F(3,2)+F(i,4) for i in range(5)]
        M=[(F(0),F(1)),(F(3,2),F(5,2))];d=e=F(1,5)
        rng=Random(55);n=0
        for _ in range(600):
            v=[x+F(rng.randrange(-24,25),1000) for x in p]
            dd=d+F(rng.randrange(-24,25),1000)
            ee=e+F(rng.randrange(-24,25),1000)
            out=reconstruct(v,dd,ee)
            self.assertEqual([(c[0],c[-1]) for c in out],independent_clusters(v,dd))
            self.assertTrue(endpoint_shape(out,M,ee))
            self.assertTrue(all(b-a<=ee for c in out for a,b in zip(c,c[1:])))
            n+=1
        r=F(1,40);q=[x+r for x in p[:5]]+[x-r for x in p[5:]]
        self.assertLessEqual(hausdorff_to_intervals(q,M),d+r)
        self.assertFalse(endpoint_shape(reconstruct(q,d+r,e),M,e))
        self.assertEqual(len(reconstruct(q,d+r,e)),1)
        a=reconstruct(p,d,e);b=reconstruct(p,d,e-F(1,100000))
        self.assertEqual(len(a[0]),6);self.assertEqual(len(b[0]),7)
        self.assertEqual(independent_clusters(p,d),[(c[0],c[-1]) for c in b])
        print("joint stable perturbations:",n,"sound boundary failure: 1/40")

    def test_persistent(self):
        rng=Random(56); lam=F(1,2)
        M=[(F(0),F(1)),(F(3,2),F(5,2))]
        outputs=[]
        for eta in [F(1,2),F(1,3),F(1,4),F(1,5)]:
            b=min(lam/16,eta/8,lam*eta/32)
            # A uniform nominal sample grid with certified error <= b/4.
            n=(2/b).__ceil__()
            base=[l+(r-l)*F(i,n) for l,r in M for i in range(n+1)]
            for _ in range(3):
                p=[x+F(rng.randrange(-4,5),16)*b for x in base]
                d=3*b/4;e=eta*F(rng.randrange(3,6),4)
                self.assertLessEqual(hausdorff_to_intervals(p,M),d)
                out=reconstruct(p,d,e)
                self.assertTrue(endpoint_shape(out,M,e))
                outputs.append((e,out))
        for e,x in outputs:
            for f,y in outputs:
                truth=[(c[0],c[-1]) for c in y]
                self.assertTrue(endpoint_shape(x,truth,max(e,f)+F(1,100000)))
        print("persistent ordered pairs:",len(outputs)**2)


if __name__=="__main__":unittest.main()
