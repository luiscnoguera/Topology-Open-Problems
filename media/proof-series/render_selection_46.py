from render_proof_series import *
D=34
C={
'm371':('A locally compact space that is not weakly orderable','Give each proposed order a branch of a binary tree.','Choose paired tails with uniform selection arrows but alternating order comparisons.','Adjoin two limits: their compact tail neighborhoods preserve continuity, but ordered limits cannot alternate.'),
'm375':('No coarsest Hausdorff selection topology','Each topology isolates all but one point and uses the strict rays at that point.','Their intersection is the ray topology: both tails converge there.','The matching pairs reverse the arrow, even though the limit pair points the other way.'),
'm376':('Strict rays recover the whole topology','Use the clopen positive intervals accumulating at the endpoint of the negative interval.','Connectedness forces a constant orientation between different intervals and min or max on each.','At zero, keep sufficiently late intervals and exclude the finitely many earlier ones with rays.'),
'm384':('A continuous minimum on compact subsets','Countably many clopen tests separate points. Encode their answers in ternary digits 0 and 2.','The first differing digit dominates the rest, so the code is injective.','Choose the minimum code on each compact. A Vietoris hit below the threshold and containment keep it near the old minimum.'),
'm421':('A nonmetrizable Fréchet Boolean group','Under CH, test functions on finite sets and the points chosen so far.','Choose each binary function to vanish on short prefixes; record its finite dependence block.','Place future points almost inside the reserved coordinates, so they miss almost every block. In the opposite model the group is metrizable.'),
'm423':('A sequence that meets every row','In the Hrušák–Ramos-García model the countable Hausdorff Fréchet groups are metrizable.','From row i choose a term in the ball of radius 1/(i+1).','The resulting sequence meets every row and converges to the common limit.'),
'm532':('Double a continuum at its separator','Every composant of an indecomposable continuum crosses the separator F.','Glue two copies exactly on F, so each lifted composant connects the two sheets.','Projection keeps different tendril classes apart. Each class is dense, yet the double is decomposable.'),
'm581':('Only the arc gives a product decomposition of F₃','At a ramification of order r, count occupied arms of a nearby configuration.','Using one, two or three arms gives M = r + choose(r,2) + choose(r,3).','Product counts must multiply. The off-center counts and singleton count are incompatible with the two factor profiles.'),
'm582':('Normalize a finite subset of an interval','Mark the minimum a and maximum a+d. Normalize the remaining points using (x−a)/d.','The shape Z contains 0 and 1; the location parameters lie in a triangle.','At d=0 all shapes identify. Straighten the triangle to a square with the collapsed edge on the bottom.'),
'm583':('The cone test for finite graphs','Cone recognition reduces necessity to a finite graph that is itself a cone.','Each ray must enter a distinct arm near the vertex, so the base is finite.','For the converse, scale each finite configuration radially by its maximum height. The zero-height fibre is one point.')
}
def frame(t,p):
 h,*caps=C[p];s=Scene(p,'VISUAL PROOF',t,D);s.head(h)
 a,b,c,d=COL[:4]; k=min(2,int(t/11));n=min(6,int(t*1.7)+1)
 if p in ('m371','m375'):
  for j in range(n):
   x=230+139*j
   upper=(j%2==0 or p=='m375')
   ya,yb=(268,427) if upper else (427,268)
   s.dot(x,ya,12,a);s.dot(x,yb,12,b)
   s.text(x,ya-23,f'a{j}',17,a);s.text(x,yb+25,f'b{j}',17,b)
   s.arrow((x,ya+(16 if yb>ya else -16)),(x,yb+(-16 if yb>ya else 16)),c)
  if k==2:
   s.text(1140,268,'limit a',20,a);s.text(1140,427,'limit b',20,b)
   if p=='m375':s.arrow((1140,392),(1140,303),a)
  if p=='m375':
   # Arrows show the selected member as their destination.
   s.text(640,522,'Matched pairs point to b; the limit pair points to a.',23)
  else:s.text(640,522,'Alternation in the proposed order is not alternation of selection.',22)
 elif p=='m376':
  s.line((157,383),(565,383),a,8);s.dot(565,383,12,a);s.text(565,430,'0',24)
  for j in range(n):
   x=585+430/(1+j)
   s.line((x,383),(x+46/(1+j),383),b,7)
  if k>=1:s.box((491,302,780,449),c);s.text(640,279,'late intervals',23,c)
 elif p=='m384':
  for i,y in enumerate((242,318)):
   s.text(211,y,('x','y')[i],26,COL[i])
   for j in range(n):
    x=329+96*j;v=(i==0 if j==2 else j%2==0)
    s.box((x-24,y-24,x+24,y+24),c if j==2 else GRID)
    s.text(x,y,'2' if v else '0',25,COL[i])
  if k==2:
   s.line((290,472),(990,472),GREY);s.dot(364,472,10,a);s.dot(795,472,10,b)
   s.line((562,441),(562,505),c);s.text(562,532,'threshold',22,c)
 elif p=='m421':
  for j in range(n):
   x=235+j*137
   s.box((x,250,x+101,404),b);s.text(x+50,308,f'Block {j+1}',21,b)
   if j<n-1:s.dot(x+116,327,9,a)
  s.text(640,498,'Cyan: reserved points outside the dependence blocks',23,a)
 elif p=='m423':
  for j in range(n):
   x=205+151*j;r=63-6*j
   s.d.ellipse((x-r,344-r,x+r,344+r),outline=GREY,width=2)
   s.dot(x,344,7,a);s.dot(x+r/3,337,9,b);s.text(x,447,f'Row {j+1}',19)
  s.text(640,521,'Chosen distances shrink to zero.',24,b)
 elif p=='m532':
  xy=[(190+i*10,397-120*abs(math.sin(i*math.pi/45))) for i in range(91)]
  s.line((190,397),(1090,397),a,5)
  s.d.line(xy,fill=b,width=5);s.dot(640,397,13,c);s.text(640,442,'F',27,c)
  s.text(303,250,'Upper sheet',23,b);s.text(303,452,'Lower sheet',23,a)
  if k>=1:s.arrow((840,322),(840,393),GREY);s.text(840,470,'projection',22)
 elif p=='m581':
  x,y=443,360
  for i in range(5):
   th=i*math.tau/5;u=(x+155*math.cos(th),y+155*math.sin(th));s.line((x,y),u,a,5)
   if i<=k:s.dot(x+102*math.cos(th),y+102*math.sin(th),12,b)
  s.dot(x,y,12,c);s.text(890,329,'count occupied arms',26,c)
  s.text(883,391,'one, two, or three',25,b)
 elif p=='m582':
  s.line((195,319),(1090,319),GREY);s.line((397,319),(866,319),a,5)
  pts=[397,509,737,866]
  for x in pts:s.dot(x,319,11,a)
  s.text(397,280,'a',22);s.text(866,280,'a+d',22)
  if k>=1:
   s.line((216,474),(1064,474),GREY)
   for x in pts:s.dot(216+848*(x-397)/469,474,10,b)
   s.text(216,511,'0',22);s.text(1064,511,'1',22)
  if k==2:s.text(640,540,'d = 0 identifies the entire normalized shape fibre.',22,c)
 elif p=='m583':
  x,y=620,368
  for i in range(5):
   th=i*math.tau/5;u=(x+166*math.cos(th),y+166*math.sin(th));s.line((x,y),u,a,5)
   if i<=3:
    rat=(0.32+0.15*i)*(max(.1,1-(t-22)/13) if k==2 else 1)
    s.dot(x+166*rat*math.cos(th),y+166*rat*math.sin(th),12,b)
  s.dot(x,y,10,c);s.text(620,566,'One common scale factor for the whole configuration',23)
 # Fit long captions to a safe width.
 cap=caps[k];fs=21
 while s.d.textlength(cap,font=font(fs,'r'))>1170:fs-=1
 s.text(640,642,cap,fs)
 return s.im
EPISODES.update({p:(lambda t,p=p:frame(t,p),D) for p in C})
if __name__=='__main__':main()
