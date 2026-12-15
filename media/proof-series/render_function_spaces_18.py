from render_proof_series import Scene,COL,GREY
from pathlib import Path
import subprocess,sys,math
D={
'm1201':('Locally convex dual layers','Finite coordinate tests|Build compact sequential layers|Recover the original space','Continuity forces each scalar linear form to use finitely many evaluations.|Finite products of compact sequential pieces map into the dual by finite sums.|Intersect the dual layers with the closed evaluation copy of X.'),
'm1202':('Weak linear dual layers','Use only weak evaluations|Assemble finite scalar sums|Pull the layers back to X','The evaluation topology is intrinsic to the weak linear space.|Bounded coefficients and compact sequential factors give compact sequential images.|Closed intersections with the evaluation copy recover sequential pieces of X.'),
'm1216':('Metacompact is not Lindelof','Build the ordinal domain|Isolate the clopen steps|Separate the two properties','Use the compact ordinal interval ending at the first uncountable ordinal.|Testing at α and α+1 isolates each clopen step.|The ordinal function space is metacompact but not Lindelof.'),
'm1218':('A missing realcompact point','Take the missing endpoint table|Match countably many observations|Use the realcompact obstruction','The table one below the final point and zero there is discontinuous.|For any countable coordinate list, late clopen cuts agree with that table.|Their real-evaluation image has a limit not represented by a continuous function.'),
'm1219':('Uncountable tightness','Approach the endpoint|Bound any countable subset|Read the tightness obstruction','Every final interval contains points strictly below the endpoint.|A countable subset of the first uncountable ordinal has a smaller bound.|The compact domain fails countable tightness, although its function space is metacompact.'),
'm1225':('Embed in a dyadic cube','Separate points and closed sets|Place X in a product of intervals|Apply the dyadic theorem','The coordinate evaluation sends X into a cube of intervals.|The interval cube is dyadic: it is a continuous image of a Cantor cube.|The dyadic function-space theorem supplies metacompactness of the target.'),
'm1226':('Compact domain, non-Lindelof Cp','Start with a compact order|Recover the closed discrete family|Refute the compact-domain claim','The ordinal interval includes its terminal point and is compact.|Continuous limits of these binary monotone steps are again clopen steps.|Compactness of the domain does not force Lindelofness of its metacompact function space.'),
'm1227':('Tightness at the final point','Mark the endpoint in the closure|Restrict to a countable selection|Choose a disjoint final interval','The ordinals below the endpoint accumulate at it.|The selected countable set lies entirely before a smaller ordinal.|A final interval avoids the selection, defeating countable tightness even for compact X.'),
'm1228':('A closed nonmetacompact witness','Take the Stone-Cech space|Embed it into the dyadic target|Read the obstruction on the closed copy','Start with the Stone-Cech compactification of an uncountable discrete space.|Continuous scalar coordinates embed it as a closed subspace of an interval cube.|The function space of this closed copy is not metacompact.'),
'm1229':('Uniform margins form closed layers','Use compactness of the domain|Make the margins countable|Refine the cover layer by layer','An interior-valued continuous function on compact X stays away from both endpoints.|The constraints 1/n <= f(x) <= 1 - 1/n define increasing closed layers.|Removing earlier layers preserves a point-finite refinement of the relative cover.')
}
def draw(i,t):
 a,h,c=D[i]; k=min(2,int(t//4)); p=(t%4)/4; s=Scene(i,a.upper(),t,12); s.head(h.split('|')[k])
 if i in ('m1216','m1218','m1219','m1226','m1227'):
  s.line((175,405),(1090,405),GREY,3)
  xs=[220,310,400,490,580,650,730,810,900,990]
  for j,x in enumerate(xs):
   hi= j<= (2+int(4*p)) if k else False
   s.dot(x,405,9 if hi else 5,COL[1] if hi else GREY)
   if i in ('m1216','m1218','m1226'):
    y=306 if j <= (3+int(6*p) if k else 3) else 373
    s.dot(x,y,8,COL[0]);s.line((x,y),(x,405),GREY,1)
  s.dot(1080,405,14,COL[2]);s.text(1080,453,'ω₁',28,COL[2])
  s.text(470,459,'bounded stages' if i not in ('m1219','m1227') else 'countable selection',24,COL[1])
  if k==2 and i in ('m1219','m1227'):s.box((800,381,1102,430),COL[0]);s.text(949,488,'final interval',23,COL[0])
 elif i=='m1229':
  s.line((190,405),(1090,405),GREY,2)
  s.text(189,444,'0',25);s.text(1090,444,'1',25)
  for j in range(k+1):
   w=190-j*45; y=275+j*48
   s.line((190+w,y),(1090-w,y),COL[j],5)
   s.text(640,y-25,'closed layer '+str(j+3),23,COL[j])
  s.dot(int(525+p*165),405,11,COL[2])
 else:
  if i in ('m1225','m1228'):
   for j in range(6):
    x=270+j*145;s.box((x,214,x+64,435),GREY)
    for m in range(3):s.dot(x+32,253+68*m,8,COL[(j+m)%3] if k>=1 else GREY)
   s.text(640,480,'continuous scalar coordinates' if i=='m1228' else 'coordinate embedding',25,COL[k])
   if k==2:s.box((245,192,1090,451),COL[2])
  else:
   for j in range(5):
    x=340+j*145
    s.dot(x,235,10,COL[j%3]);s.text(x,205,'δ'+str(j+1),24,COL[j%3])
    z=(int(x+(640-x)*p), int(250+144*p))
    s.line((x,249),z,COL[j%3],3)
    if k:s.box((x-35,371,x+35,419),COL[j%3])
   if k==2:s.line((300,396),(980,396),COL[2],3)
   s.text(640,471, 'locally convex case' if i=='m1201' else 'weak linear case',26,COL[2])
 s.cap(c.split('|')[k]);return s.im
if __name__=='__main__':
 i=sys.argv[1];Path('out').mkdir(exist_ok=True)
 p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','8','-i','-','-c:v','libx264','-preset','ultrafast','-crf','29','-threads','1','-pix_fmt','yuv420p','out/'+i+'-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(96):p.stdin.write(draw(i,n/8).tobytes())
 p.stdin.close();sys.exit(p.wait())
