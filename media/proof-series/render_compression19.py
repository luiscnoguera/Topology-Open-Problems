import sys,subprocess
from pathlib import Path
from render_proof_series import Scene,COL,GREY
data={
'1232':('Finite sensitivity on a Cantor cube','DYADIC COORDINATES',['A basic cylinder observes finitely many coordinates.','Compactness makes each real-valued function nearly constant on fine cylinders.','Recover point-finite refinements using the finite sensitivity labels.','The product has uncountably many coordinates and is nonmetrizable.'],['Product points','Finite sensitivity','Point-finite refinement']),
'1233':('Finite endpoint recovery','ORDINAL FUNCTION SPACES',['A finite ordinal cut decomposes the interval into blocks.','The two boundary values detect whether a cut is relevant.','Recover finitely many candidate endpoint patterns at any function.','Combine with the credited sigma-metacompact cover construction.'],['Ordinal blocks','Endpoint tests','Point-finite refinement']),
'1234':('Rational ranks bound overlaps','ORDINAL FUNCTION SPACES',['Encode a rational step function by its finite coefficient table.','Each listed coefficient must avoid finitely many lower-ranked rationals.','At any b a neighborhood index can only use support and ranks bounded by b.','Intersect with the original cover; the resulting refinement is point-finite.'],['Support of b','Possible ranks','Finite candidates']),
'1235':('The identity ordinal embedding','ORDINAL FUNCTION SPACES',['Start with the compact ordinal interval and its finite cuts.','Take the target space to be the ordinal interval itself.','The finite-cut theorem supplies metacompactness of its Cp.','The identity map K → K is the required embedding.'],['Ordinal interval','Take Y = K','Metacompact Cp']),
'1301':('Exact Borel rank in GH space','HYPERSPACE DIMENSION',['At each scale demand a small-mesh cover of order at most n+1.','A strict diameter and cover margin persist under nearby GH approximations.','Intersect countably many open scale conditions to obtain Dₙ.','Finite spaces are dense; tiny higher-dimensional pieces force empty interior.'],['Small mesh','Open test','G-delta, not F-sigma']),
'1310':('Dimension detects an infinite branch','WIJSMAN HYPERSPACES',['Encode a tree in a closed subset of a suitable Polish space.','A branch is a coherent choice of a node at every depth.','The construction makes ill-founded trees correspond to dimension at least n.','Continuous reduction from ill-foundedness rules out a Borel family.'],['Tree code','Closed set','Dimension ≥ n']),
'1345':('Decode a weak C family','BINARY SEPARATION',['Compress the closed family into A = union of the Fᵢ and a second closed set B.','B consists of the points outside the union of the disjoint Oᵢ.','Intersect G with the Oᵢ and assign the neighborhood H to one distinguished index.','The recovered union is exactly G ∪ H; use the same test in all finite arities.'],['Many closed sets','Binary pair','Recovered union']),
'1348':('Remove countably many collisions','BINARY SEPARATION',['Closed systems in a subspace can acquire new intersections in the ambient space.','Mark the pairwise intersections of their ambient closures.','Delete the countably many marked closed sets to obtain a G-delta hull.','The hull contains the subspace; refine there and restrict.'],['Ambient closures','Delete collisions','Restrict refinement']),
'1349':('Compatible tests defeat property C','BING–MICHAEL SPACE',['Each principal point has its own binary observer. Finite supports give point-finiteness.','A partition coordinate yields disjoint refinements of finite covers, giving dimension zero.','Uncountably many principal points must be covered in the same inning.','Two finite tests agree on their common root; their union gives a point in both.'],['Finite tests','Common root','Collision']),
'1350':('Binary recovery for weak C','BINARY SEPARATION',['Use collectionwise normality to choose disjoint neighborhoods of a discrete closed system.','Collapse those neighborhoods to a single binary separation test.','Finite covering dimension supplies the needed binary separation.','Intersect back with each disjoint neighborhood to recover a weak C refinement.'],['Discrete family','Binary separator','Weak C refinement'])}
def draw(i,t):
 title,topic,caps,labels=data[i[1:]];s=Scene(i,topic,t,16);s.head(title)
 k=min(3,int(t/4));p=(t%4)/4
 if i in ('m1232','m1233','m1234','m1235'):
  for j in range(6):
   x=260+j*150
   for h in range(3):
    z=(j+h*2)%5
    if i=='m1234':
     s.line((x-31,430),(x-31,430-z*42),COL[h] if j <=k+2 else GREY,14)
    else:
     s.line((x-57,260+68*h),(x+52,260+68*h),COL[h] if j <=k+2 else GREY,8)
     s.dot(x+52,260+68*h,8,COL[2])
   s.text(x,465,f'c{j+1}' if i=='m1234' else f'α{j+1}',24)
  if k: s.line((198,489),(250+150*(k+2)+60*p,489),COL[1],5)
 elif i=='m1310':
  for h in range(4):
   for j in range(h+1):
    x=640+125*(j-h/2);y=190+88*h
    if h:s.line((640+125*(min(j,h-1)-(h-1)/2),y-88),(x,y),GREY,3)
  for h in range(4):
   for j in range(h+1):
    x=640+125*(j-h/2);y=190+88*h
    s.dot(x,y,12,COL[1] if j==0 and h<=k else COL[0])
 elif i=='m1349':
  for j,(x,bit) in enumerate([(370,'x(A)=1'),(640,'x(R)=0'),(910,'x(B)=1')]):
   s.box((x-95,295,x+95,380),COL[j]);s.text(x,338,bit,29,COL[j])
  s.text(498,259,'First test',24);s.text(780,420,'Second test',24)
  s.line((370,280),(640,280),COL[0],4);s.line((640,395),(910,395),COL[2],4)
  if k>=2:s.text(640,480,'One finite vector satisfies both tests',28,COL[1])
 else:
  for j in range(3):
   x=375+240*j;y=336+int(28*p)*(j-1)
   w=150 if i=='m1348' else (108 if i=='m1301' else 71)
   if i=='m1348' and k>=2:w=63
   s.d.ellipse((x-w,y-68,x+w,y+68),outline=COL[j],width=5)
   s.dot(x,y,11,COL[j])
   s.text(x,y+100,['F₁','F₂','F₃'][j] if i!='m1301' else ['U₁','U₂','U₃'][j],24)
  if i in ('m1345','m1350') and k>=1:
   s.box((260,235,1020,418),COL[0]);s.text(520,202,'A in G',25,COL[0]);s.text(1100,205,'B in H',25,COL[1]);s.dot(1100,336,14,COL[1])
  elif i=='m1348' and k<2:
   for x in (495,735):s.dot(x,329,14,COL[4]);s.text(x,395,'collision',19,COL[4])
  elif k>=1:s.line((270,205),(270+700*p,205),COL[2],6)
 s.cap(caps[k],labels[min(k,2)]+'  |  Schematic diagram of the written proof')
 return s.im
if __name__=='__main__':
 i=sys.argv[1];Path('out').mkdir(exist_ok=True)
 p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','10','-i','-','-c:v','libx264','-preset','ultrafast','-crf','30','-threads','1','-pix_fmt','yuv420p',f'out/{i}-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(160):p.stdin.write(draw(i,n/10).tobytes())
 p.stdin.close();sys.exit(p.wait())
