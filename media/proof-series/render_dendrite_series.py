from render_proof_series import *
D=32
T={
691:("Chaotic and strongly chaotic dendrites",["Cut at finitely many branch points to obtain closed cells.","Match marked betweenness for homeomorphisms; use gap-free injections for embeddings.","Matched arbitrarily small cells cannot stay a definite distance apart.","This is the structural chaos criterion, with dense branch points in the nontrivial case."]),
692:("Rigid and strongly rigid dendrites",["Mark the branch points and record which marks lie between two others.","Small arcs and the two-cut obstruction extend isomorphisms from the dense marks.","For a gap-free injection the image closure is arc-convex and carries the recovered copy.","Rigidity and strong rigidity mean only the identity passes their respective tests."]),
693:("When the five lifting conditions agree",["Each light map in the class must lift arcs through their preimage components.","Components above shrinking arcs shrink to the totally disconnected fiber.","The restriction to a dendrite is open; Whyburn supplies the pointed lift.","For classes containing the light open maps, arc confluence gives exactly the equivalences."]),
694:("The maximal class for pointed lifting",["A lift of an arc through x remains in the component of its preimage containing x.","The lifted arc maps onto the whole target arc: pointed lifts force arc confluence.","Conversely, shrinking arc components give openness on dendrites and a pointed lift.","Among light maps in compact metric spaces, the maximal class is arc-confluent maps."]),
697:("An interval quotient of a square",["Project the square onto a horizontal interval.","Each vertical fiber is connected, so the projection is monotone.","The boundary is a circle, so the square cannot be a dendrite.","Containing an arc and mapping monotonically onto it are not sufficient."]),
699:("Literal omega-P dendrites",["The dyadic adding machine on Cantor digits has nonperiodic recurrent points.","Extend across complementary gaps by affine interpolation.","Retract any nondegenerate dendrite onto an arc; the transported orbits stay on it.","Only the singleton satisfies nonwandering equals periodic for every map."]),
700:("Finite periodic sets on finite trees",["A nonwandering point x has a nearby y returning near x.","Replace the initial and final points of the returning orbit by x.","Continuity makes both replacement jumps small: x is chain recurrent.","Li–Ye gives chain recurrence equal to periodicity here, so the nonwandering set is finite."]),
701:("Countably many periodic points, continuum many nonwandering",["On Cantor digits, the dyadic adding machine is recurrent and nonperiodic.","The affine gap extensions cycle the depth-n labels modulo 2ⁿ.","The return map on each gap is s ↦ 2 − 7s/3; its only periodic point is 3/5.","Countably many gaps supply countably many periodic points; all Cantor points are nonwandering."]),
704:("Isolation under mutual monotone surjections",["Three target directions give a source median in the target branch fiber.","Maps each way between finite branch sets induce bijections.","Valence inequalities along the induced cycles become equalities.","Betweenness and matching terminal arms recover the dendrite. Infinite case: published Theorem 8.1."]),
705:("The finite-branch conjecture",["The conjecture asks whether finite branching forces isolation under mutual monotone maps.","Recover branch vertices by medians, and the incidence of arcs by betweenness.","Match terminal arms by valence; the arms form null families, so the gluing is continuous.","The conjecture holds. With the published infinite case this is an exact classification."])}
def run(t,n):
 title,steps=T[n]; s=Scene("m"+str(n),"DENDRITES AND ARCS",t,D); s.head(title if len(title)<50 else "Periodic and nonwandering points")
 k=min(3,int(t/8)); a,b,c,d=COL[:4]
 def dot(x,y,col,r=10):s.dot(x,y,r,col)
 def line(x,y,z,w,col=a):s.line((x,y),(z,w),col,5)
 def branch(x,y,col):
  for dx,dy in [(-120,-85),(-85,109),(126,62)]:line(x,y,x+dx,y+dy,col);dot(x+dx,y+dy,col,7)
  dot(x,y,WHITE)
 if n==697:
  s.box((235,205,1020,475),a)
  for j in range(1,10):line(235+j*78,206,235+j*78,474,b if j==int(t)%9+1 else GRID)
  line(235,540,1020,540,c);s.arrow((625,410),(625,532),c);s.text(625,575,"first coordinate",23,c)
 elif n in [699,701]:
  for i,x in enumerate([240,350,480,590,710,820,950,1060]):
   dot(x,260,a);s.text(x,225,format(i,"03b")[::-1],21)
   if i<7:s.arrow((x+13,260),([240,350,480,590,710,820,950,1060][i+1]-13,260),GREY)
  if n==701:
   line(280,471,1000,471,b);dot(712,471,d);s.text(712,524,"periodic point at 3/5",23,d)
  else:
   branch(635,430,b);s.arrow((635,430),(807,492),d);s.text(915,510,"arc retract",23,d)
 elif n==700:
  pts=[(280,445),(410,275),(590,225),(765,325),(345,433)]
  s.d.line(pts,fill=GRID,width=7)
  for j,p in enumerate(pts):
   dot(*p,a if j in [0,4] else b)
   s.text(p[0],p[1]-33,["y","f(y)","…","…","return"][j],21)
  dot(305,470,d); s.text(340,510,"x",24,d)
  if k>=1:s.arrow((315,460),(401,290),d);s.arrow((340,447),(320,467),d)
 elif n in [693,694]:
  for j in range(3):
   y=244+j*85
   line(290,y,820,y,COL[j]);dot(290,y,COL[j]);dot(820,y,COL[j])
  s.text(215,330,"x",25);s.arrow((820,443),(820,515),d);line(290,535,820,535,d)
  s.text(930,535,"target arc",23,d);s.text(640,185,"schematic components over an arc",22)
 else:
  branch(414,335,a);branch(872,335,b)
  if n in [691,692]:
   for x in (414,872):
    for dx,dy in [(-64,-47),(-48,59),(66,32)]:dot(x+dx,335+dy,d,7)
   s.text(640,535,"Marked branch points and the arcs between them",25,d)
  else:
   s.arrow((557,316),(720,316),c);s.arrow((720,361),(557,361),d)
   s.text(640,535,"Mutual monotone maps preserve the finite branch skeleton",23)
 if k>=1:
  s.box((105,555,1175,597),GRID,"#0a1623")
  s.text(640,576,("Return along nearby orbit points" if n==700 else "Schematic diagram"),19,GREY)
 s.cap(steps[k])
 return s.im
EPISODES.update({"m"+str(n):(lambda t,n=n:run(t,n),D) for n in T})
if __name__=="__main__": main()
