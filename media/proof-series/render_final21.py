import sys, subprocess, math
from pathlib import Path
from render_proof_series import Scene,COL,GREY
D={
'm1422':('Marked sets are not an open functor',['A shared mark gets trapped','One late mark escapes every test','The image is not a neighborhood'],['K = {a,b}, L = {a,c}; all source marks must be a.','Hold the target sets fixed. Move only mark k to 1.','The displaced points approach the image but never lift to this neighborhood.']),
'm1423':('Openness does not survive the square',['Take row and column maxima','Prescribe nearby marginals','Every lift leaves the neighborhood'],['Start with the diagonal weight array. Its two marginals are both (1,1).','For t < 1, row maxima are (t,1) and column maxima are (1,t).','The bottom-right entry is at most t, forcing the bottom-left entry to be 1.']),
'm1428':('Recovering a power functor',['Read the two-point algebra','Recover finite labels by indicators','Pass to compact spaces'],['Products and Boolean operations make F(2) a compact Boolean algebra 2ᴵ.','Characteristic functions recover the subsets and maps of finite cubes.','Use finite clopen partitions, then descend through a compact quotient.']),
'm1429':('Spectral recovery from one object',['Check the kernel on the Hilbert cube','Separate by metric coordinates','Find a cofinal closed subsystem'],['Embedding a compact metric space into Q transports the kernel test.','All metric projections agree; their inverse-limit coordinates separate points.','Iterate stage factorization and take suprema under the spectral hypotheses.']),
'm1433':('The spectral reflection',['Record binary open-set observations','Take the prime-filter spectrum','Recover the universal arrow'],['A point records membership in each ICO open.','Prime filters form a spectral space with basic opens D(U).','Pull a compact open V back along f; its membership determines the unique extension.']),
'm1434':('The Jacobson spectral reflection',['A two-point observer is a retract','The universal arrow fixes all open data','Test compactness and Jacobson density'],['The generic point and one closed point in J form a copy of Sierpiński space.','Universality for J transfers to S; their maps classify opens.','The answer is exactly the compact Jacobson T₀ case, with soberification as reflection.']),
'm1435':('A profile criterion for reflection',['Collapse identical ICO profiles','Cofinite-fiber symmetry obstructs missing points','Test the profile space itself'],['Two points with identical ICO observations receive the same profile.','The symmetry argument forces the universal arrow to be onto.','The reflection exists exactly when this profile space is TD and its basic ICO opens are compact.']),
'm1497':('A nontransitive anti-atom',['Orient a high-girth graph','Budget short paths and partitions','A transitive refinement becomes discrete'],['Orient in increasing color order. Short directed paths have controlled uniqueness.','Walk budgets and finite partitions generate a nondiscrete quasi-uniformity.','A rank partition isolates the diagonal in any transitive refinement; use Zorn.']),
'm1498':('Recognizing infima of anti-atoms',['Compose compatible edge observations','Recover the least admissible hull','Test minimal generators'],['Joint composition retains compatible endpoints of successive edges.','H closes under the admissibility rules on the Stone space.','Take minimal off-diagonal generators inside C; their hull must recover C.']),
'm1499':('A non-anti-atom maximal avoider',['Unbounded chromatic number forces an edge','Amalgamate successive edge observations','A strictly finer join stays nondiscrete'],['Finite partitions cannot color every edge in the high-chromatic blocks properly.','An equal-marginal edge ultrafilter forces an off-diagonal path endpoint.','Even a maximal quasi-uniformity omitting T can be refined nondiscretely by fil(T).']),
'm1500':('Even walks obstruct anti-atom recovery',['Separate arbitrary and even walks','Amalgamate with the same parity','Every anti-atom above U contains V'],['U uses arbitrary short walks; V restricts to even short walks.','Joint composition and the common parity bit give an even endpoint.','U is strictly below V, so these anti-atoms cannot recover U as their infimum.'])
}
def node(s,x,y,l,c=0):
 s.dot(x,y,31,'#153046',COL[c]);s.text(x,y,l,21)
def chain(s,labels,k,c=0):
 xs=[194+895*j/max(1,len(labels)-1) for j in range(len(labels))]
 for j in range(len(xs)-1):s.arrow((xs[j]+33,337),(xs[j+1]-35,337),COL[c] if j<=k else GREY)
 for j,x in enumerate(xs):node(s,x,337,labels[j],(c+j)%5)
def cards(s,labels):
 for j,l in enumerate(labels):
  x=235+j*400;s.box((x-160,267,x+160,412),COL[j]);s.text(x,339,l,29,COL[j])
  if j<2:s.arrow((x+162,339),(x+234,339),GREY)
def draw(i,t):
 title,heads,caps=D[i];s=Scene(i,title.upper(),t,15);k=min(2,int(t/5));phase=t%5
 s.head(heads[k])
 if i=='m1422':
  for j,l in enumerate(['a','b','c']):node(s,245+j*110,245,l,j)
  s.box((198,202,410,288),COL[0]);s.line((246,303),(465,303),COL[2],4)
  s.text(744,242,'f(a)=0; f(b)=f(c)=1',32)
  for j in range(9):
   v=k and j==min(8,int(phase)+3);node(s,205+j*106,440,'1' if v else '0',3 if v else 0)
 elif i=='m1423':
  t0='t' if k else '1'
  for r in range(2):
   for q in range(2):
    x,y=540+180*q,259+121*r;s.box((x-64,y-49,x+64,y+49),COL[(r+q)%3])
    s.text(x,y,[[t0,'0'],['1' if k==2 else '0', '≤ t' if k else '1']][r][q],37)
  for x,y,l in [(540,504,'1'),(720,504,t0),(924,259,t0),(924,380,'1')]:s.text(x,y,l,30,COL[3])
  s.text(630,558,'Column maxima below · Row maxima to the right',23)
 elif i in ('m1428','m1429','m1433','m1434','m1435'):
  labels={'m1428':[('2','F(2)','2ᴵ'),('Finite n','Indicators','nᴵ'),('Clopen limits','Quotient','F(X) ≅ Xᴵ')],
   'm1429':[('X metric','Embed in Q','Kernel test'),('X compact','Metric images','Limit recovery'),('Factor at i','Later stage j','Supremum d')],
   'm1433':[('Point x','ICO opens','Membership'),('Lattice L','Prime filters','Basic D(U)'),('Open V','Pull back','Unique factor')],
   'm1434':[('J','Retract S','Open observer'),('O(R)','Pullback','O(X)'),('T₀ quotient','Compact Jacobson','Soberification')],
   'm1435':[('Points of X','ICO membership','Profiles'),('Universal arrow','Symmetry','Surjectivity'),('Profile space','TD','Compact ICO basics')]}[i][k]
  cards(s,labels)
  if i in ('m1433','m1435') and k<2:
   for j in range(6):node(s,365+j*108,487, str(int((j+k)%3!=0)),j%3)
  elif i=='m1429':s.text(640,494,['Kernel inclusion on Q','Inverse-limit projections jointly separate','Completeness, weight, continuity and surjectivity'][k],30,COL[3])
 elif i=='m1497':
  if k<2:
   ps=[(233,340),(437,238),(437,444),(644,340),(850,245),(1020,339)]
   for j,(a,b) in enumerate([(0,1),(0,2),(1,3),(2,4),(3,5),(4,5)]):
    if phase>.25*j:s.arrow(ps[a],ps[b],COL[j%4])
   for j,(x,y) in enumerate(ps):node(s,x,y,str(j+1),j%4)
  else:cards(s,('Preorder','Rank partition','Only diagonal'))
 elif i=='m1498':
  if k<2:
   chain(s,('x','y','z'),1)
   if k:s.arrow((225,457),(1055,457),COL[3]);s.text(640,505,'Recover the composed endpoint',31)
  else:cards(s,('M ∩ C','Hull H','Compare to C'))
 elif i=='m1499':
  if not k:
   points=[(635+230*math.cos(j*6.283/9),346+150*math.sin(j*6.283/9)) for j in range(9)]
   for j,a in enumerate(points):
    b=points[(j+1)%9];s.line(a,b,COL[0],3)
   for j,(x,y) in enumerate(points):node(s,x,y,str(j),j%3)
   s.text(640,549,'Schematic finite block',25,GREY)
  elif k==1:chain(s,('x','y','z'),2,1);s.text(640,492,'Equal marginals allow a joint lift',31)
  else:cards(s,('Maximal omitter','Join with fil(T)','Still nondiscrete'))
 else:
  chain(s,('x','a','b','c','y'),min(4,int(phase)+1),k)
  s.text(640,495,['A length-four walk is even','Two equal parity bits add to zero','U ⊊ V ⊆ every anti-atom above U'][k],32,COL[3])
 s.cap(caps[k], 'Schematic proof diagram; see the written solution for the full argument.')
 return s.im
if __name__=='__main__':
 i=sys.argv[1];Path('out').mkdir(exist_ok=True)
 p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','8','-i','-','-c:v','libx264','-preset','ultrafast','-crf','31','-threads','1','-pix_fmt','yuv420p',f'out/{i}-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(120):p.stdin.write(draw(i,n/8).tobytes())
 p.stdin.close();sys.exit(p.wait())
