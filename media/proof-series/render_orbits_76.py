from render_proof_series import *
D=30
T={
747:("Non-Borel endpoints in a dendroid",["Fold initial intervals by a radius that vanishes exactly on a G-delta set G.","Glue equal negative heights over the same Cantor label f(c). Saturated cuts recover the arcs.","A stem tip is an endpoint exactly when its label is outside f(G).","The stem transversal is compact and f(G) is non-Borel."]),
750:("Two shore sets, a nonshore union",["Fold short intervals at height 1/3 and 2/3 on disjoint dense sets of labels.","The corresponding dense families of arcs avoid one closed level set at a time.","Any continuum meeting both low and high regions must cross at least one of the levels.","Separate shore approximations do not combine."]),
751:("Three orbits of a compactified ray",["Positive ray points are cut points, and bounded reparametrizations move any one to any other.","The noncut points are 0 and the remainder. A nondegenerate remainder distinguishes 0.","The remaining orbit has to be the whole remainder: test pairs by marked matching.","With singleton remainder the two arc endpoints can be exchanged."]),
753:("A unique cut point and two orbits",["First test that deleting p disconnects the continuum.","Require a second point q with connected deletion.","Simultaneous matching fixes p and moves q to every other point.","Cut status is invariant, so p is unique and its complement is one orbit."]),
754:("Pointed two-homogeneity",["Mark p on both sides. Mark x on the source and y on the target.","At each finite scale use the same matching table for both marks.","Uniform control recovers one homeomorphism realizing both requirements.","Fix p and send x to y, for every pair distinct from p."]),
756:("Two orbits in a circle-like continuum",["Take cycles of endpoint-collapsed arcs of pseudo-arcs, refining compatibly.","The inverse limit projects atomically onto a dyadic solenoid.","Junction fibers are singletons; the others are terminal pseudo-arcs.","Block automorphisms move within each type, and terminal continua distinguish the types."]),
758:("Two orbits in cut-free finite graphs",["Suppress degree-two vertices. A circle already has just one orbit.","The reduced multigraph has no loops, bridges or cut vertices, and degree at least three.","Check transitivity separately on vertices and on unoriented edges.","Graph automorphisms extend along intervals and move any chosen interior points."]),
763:("A two-orbit cone from a homology sphere",["Start with a nonsimply connected triangulated homology sphere H and put X = C²H.","Three cones are a join with a triangle, hence the cone on the double suspension of H.","Edwards–Cannon makes that double suspension a sphere, so CX is a ball.","Local homology separates the boundary from the interior. Each is transitive."]),
764:("Two orbits of a manifold suspension",["Collapse the two boundary copies of M to suspension poles.","Reflection exchanges poles, and the product structure moves points within the band.","Nonzero intermediate mod-two homology of M appears in shifted local homology at a pole.","It vanishes in that degree in the Euclidean band, so the two orbits are distinct."]),
771:("A singleton cannot be inside the disk",["A connected subcontinuum projects to one transverse label.","On a small connected parameter disk this label stays fixed.","In the line-embeddable fiber, record the two endpoints of each interval.","Invariance of domain forbids an open image in a half-plane through its edge."])}
def run(t,n):
 title,steps=T[n]; s=Scene("m"+str(n),"CONTINUA AND ORBITS",t,D);s.head(title)
 a,b,c,d=COL[:4]; k=min(3,int(t/7.5))
 def lin(x,y,z,w,col=a):s.line((x,y),(z,w),col,4)
 def dot(x,y,col=a,r=10):s.dot(x,y,r,col)
 def circle(x,y,r,col):s.d.ellipse((x-r,y-r,x+r,y+r),outline=col,width=4)
 if n in [747,750]:
  for j in range(7):
   x=275+120*j;lin(640,523,x,210,a)
   if n==747:dot(x,210,b if j%3 else d)
  if n==750:
   for h,col in [(323,b),(433,d)]:lin(240,h,1040,h,col)
   s.text(960,297,"height 2/3",21,b);s.text(960,454,"height 1/3",21,d)
  else:
   s.text(640,166,"stem tips over Cantor labels",24);s.text(640,565,"Color tags distinguish endpoint status on this transversal.",21)
 elif n==751:
  pts=[(215,480),(320,413),(420,352),(510,389),(594,434),(670,391),(732,340),(797,370),(850,400),(907,357),(965,317)]
  s.d.line(pts,fill=a,width=4);dot(*pts[0],b);s.text(212,526,"0",26,b)
  circle(1002,327,76,c);s.text(1002,328,"R",30,c);dot(585,431,d)
  s.text(554,500,"positive ray orbit",24,d)
 elif n in [753,754]:
  for x in (390,900):
   if n==753:
    circle(x-79,355,79,a);circle(x+79,355,79,b);dot(x,355,c)
   else:
    circle(x,355,140,a)
    for j in range(20):
     ang=j*math.tau/20;dot(x+136*math.cos(ang),355+136*math.sin(ang),GREY,4)
    dot(x,215,c);dot(x+(76 if x<500 else -76),467,b)
   s.text(x,198 if n==754 else 528,"p",24,c)
  s.arrow((556,350),(728,350),d);s.text(642,293,"one map",23,d)
 elif n==756:
  for j,(x,r) in enumerate(((327,105),(850,151))):
   circle(x,349,r,a)
   for h in range(4+4*j):
    th=math.tau*h/(4+4*j);dot(x+r*math.cos(th),349+r*math.sin(th),b,7)
    if k>=1:
     th+=math.pi/(4+4*j)
     z=x+r*math.cos(th);w=349+r*math.sin(th)
     s.d.ellipse((z-13,w-6,z+13,w+6),outline=c,width=3)
  s.arrow((680,351),(460,351),d);s.text(640,560,"Junction tags and nondegenerate fibers",23)
 elif n==758:
  for j in range(3):
   s.d.arc((335,223-40*j,951,475+40*j),180,360,fill=COL[j],width=5)
  lin(335,349,951,349,c);dot(335,349,d);dot(951,349,d)
  dot(640,223,b);s.text(640,508,"Branch vertices and open-edge interiors",25)
 elif n in [763,764]:
  for x,h in [(640,194),(640,513)][:1 if n==763 else 2]:
   dot(x,h,b);lin(x,h,380,353);lin(x,h,900,353)
  s.d.ellipse((380,307,900,400),outline=a,width=4);dot(813,320,d)
  s.text(961,340,"band" if n==764 else "base / boundary",22,a)
  s.text(640,560,"Schematic join: collapsed ends are marked in orange",22)
 else:
  for j in range(4):lin(137,228+j*65,522,228+j*65,b if j==1 else a)
  lin(235,293,416,293,d);dot(235,293,d);dot(416,293,d)
  s.arrow((550,350),(681,350),GREY)
  s.d.polygon([(741,187),(1101,187),(741,547)],fill="#112c34")
  lin(741,547,1101,187,a);dot(882,406,b)
  s.text(967,476,"diagonal u = v",22,b);s.text(927,225,"u ≤ v",23)
 s.cap(steps[k]);return s.im
EPISODES.update({"m"+str(n):(lambda t,n=n:run(t,n),D) for n in T})
if __name__=="__main__":main()
