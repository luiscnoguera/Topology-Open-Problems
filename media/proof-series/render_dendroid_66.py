from render_proof_series import *
D=33
P={
709:("Recover a contraction from finite stacks","stack",("Stack copies of a finer metric net at more time samples.","Fix the original vertex at time zero; assign one common color at time one.","Uniform distance controls recover continuity. The boundary colors recover the identity and a constant.")),
716:("Test every subcontinuum by connected samples","stack",("A Hausdorff-Cauchy sequence of proximity-connected samples represents a subcontinuum.","On its time stack, use only colors from that same sample. Require the contraction boundary conditions.","The limit deformation stays in the limiting subcontinuum. Apply the test to every sampling sequence.")),
721:("Recover Kelley approximation from arcs","arc",("Move the marked point x a little to z. For each sampled endpoint yᵢ, choose wᵢ close by.","Keep every new arc [z,wᵢ] close to its original arc [x,yᵢ]. The new arcs connect through z.","Their union lies near K, and the endpoints approximate a finite net of K. This gives Hausdorff approximation.")),
722:("Fix the singleton columns throughout time","subset",("Each column is a nonempty sample subset. Stack the columns across time levels.","At time zero use the input subset. At time one use singletons. Keep every singleton column constant.","Recover a continuous deformation in the Hausdorff hyperspace. These boundary conditions survive the limit.")),
723:("Recover a retraction from one layer","subset",("Take all nonempty subsets of the sample net as inputs.","Give each input one output vertex. On a singleton the output must be that same vertex.","The common controls recover a continuous map into X fixing the singleton copy. No homotopy is required.")),
725:("A mean is a consistent choice on unordered pairs","clique",("Identify (x,y) and (y,x). Singleton inputs come from the diagonal.","For s sample vertices there are s(s+1)/2 unordered inputs, counting singletons.","A full clique chooses one output per input with common distance controls. Recover a symmetric idempotent mean.")),
726:("Mean colors need not lie on the connecting arc","clique",("Use one input for each unordered pair, including each singleton.","A color is any sample vertex; only singleton colors are prescribed. Edges check pairwise distance bounds.","A full clique covers every input. Its recovered map fixes the diagonal and gives the mean on the dendroid.")),
732:("Smooth dendroid means use the same clique test","clique",("At a finite scale, list a candidate color for each pair assignment.","Check all active distance bounds between distinct inputs. Choose a full compatible clique.","Recovery makes the mean continuous, symmetric and idempotent. Neither associativity nor internality is required.")),
735:("Select a vertex inside each connected sample","internal",("Keep only sample subsets connected by edges of length at most 3η.","Allow only vertices of the input subset as colors. Hausdorff-near inputs have controlled outputs.","If Aₙ converges to K and chosen vertices converge, the limit lies in K. The recovered map is a selection.")),
736:("Internal finite selections on fans","internal",("Proximity-connected samples approximate subcontinua of the fan.","Choose inside each input sample, not anywhere in the fan. Control choices by Hausdorff distances.","As the samples converge to K, their selected vertices stay arbitrarily close to K. The limit is in K."))
}
def scene(t,p):
 h,m,b=P[p];s=Scene("m"+str(p),"CHAPTER 35  /  DENDROID PROOF",t,D);s.head(h)
 a,c,f,g=COL[:4]; k=min(2,int(t/11));q=min(1,(t-11*k)/7)
 if m=="stack":
  for j,y in enumerate((475,370,265)):
   s.text(238,y,("time 0","middle","time 1")[j],22)
   for i in range(6):
    x=360+i*104
    if i:s.line((x-104,y),(x,y),GRID,3)
    if j:s.line((x,y+105),(x,y),GRID,2)
    col=((COL+("#ffdd88",))[i] if j==0 else g if j==2 else COL[(i+1)%5]) if j<=k else GREY
    s.dot(x,y,12,col)
  s.text(629,550,"One common modulus across the finer stacks",25,g)
 elif m=="arc":
  for j,y in enumerate((222,335,461)):
   s.line((342,357),(694,y),(180,180,180),5);s.line((366,377),(727,y+18),a,4)
   s.dot(694,y,9,c);s.dot(727,y+18,10,a)
   s.text(761,y+18,f"w{j+1}",22,a)
  s.dot(342,357,12,c);s.dot(366,377,12,a)
  s.text(313,338,"x",23,c);s.text(339,413,"z",23,a)
  if k>0:s.text(640,537,"New arcs share the perturbed point z.",24)
 elif m=="subset":
  for i,v in enumerate(("{a}","{b}","{a,b}","{a,c}","{a,b,c}")):
   x=264+i*185;s.text(x,199,v,25)
   if p==722:
    if i==0:
     for y,lab in ((464,"time 0"),(374,"middle"),(284,"time 1")):s.text(125,y,lab,18,GREY)
    for j,y in enumerate((464,374,284)):
     lab=v if i<2 or j==0 else ("{c}" if j==2 else "{b,c}")
     s.box((x-74,y-30,x+74,y+30),a if i<2 else GREY);s.text(x,y,lab,22)
   else:
    s.arrow((x,245),(x,340),GREY)
    s.dot(x,393,13,COL[(i+min(k,1))%5] if i>1 else COL[i])
    s.text(x,445,("a","b","b","c","a")[i],24)
 elif m=="clique":
  nodes=[(640+220*math.cos(i*math.tau/6),374+154*math.sin(i*math.tau/6)) for i in range(6)]
  u=min(6,2+k+int(3*q))
  for i in range(u):
   for j in range(i):s.line(nodes[i],nodes[j],GRID,3)
  for i,(x,y) in enumerate(nodes):
   if i<u:
    s.dot(x,y,32,COL[i%5]);s.text(x,y,("aa","ab","ac","bb","bc","cc")[i],19,BG)
  s.text(640,574,"A clique vertex represents an input and its chosen color.",23)
 else:
  pts=[(522,379),(450,326),(349,247),(602,294),(666,226),(502,490),(745,446),(829,471)]
  for i,j in ((0,1),(1,2),(0,3),(3,4),(0,5),(0,6),(6,7)):
   s.line(pts[i],pts[j],a if i<4 and j<5 else GRID,4)
  for i,(x,y) in enumerate(pts):s.dot(x,y,10,a if i<5 else GREY)
  if k>=1:
   i=1 if k==1 else 2;s.dot(*pts[i],17,c);s.text(807,342,"Chosen vertex stays in A",24,c)
 cap=b[k];z=21
 while s.d.textlength(cap,font=font(z,"r"))>1160:z-=1
 s.text(640,642,cap,z)
 return s.im
EPISODES.update({f"m{p}":(lambda t,p=p:scene(t,p),D) for p in P})
if __name__=="__main__":main()
