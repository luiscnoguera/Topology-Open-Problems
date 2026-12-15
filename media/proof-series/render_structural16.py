import sys,subprocess,math
from pathlib import Path
from render_proof_series import Scene,COL
D={
'512':('Deleting an interval lap',['Choose a minimum-height interior lap','Factor the remaining fold','Lift with Krasinkiewicz–Minc','Embed into a finite pseudoarc power'],['The metric case is affirmative; the unqualified case has a nonmetric counterexample.','The elementary step reduces the number of laps.','Closed-fold branches and bounded extensions control error.','General position and summable errors retain separation.']),
'513':('Embedding into 2n+1 pseudoarcs',['Separate points at a finite stage','Lift through the next interval map','Spend less than the separation margin','Pass to compatible limits'],['For a metric HI continuum of dimension n, use 2n+1 coordinates.','Minimum-lap factorization reduces the lift to elementary folds.','Summable bounds preserve earlier separation tests.','Distinct points stay separated in the inverse limit.']),
'603':('Indecomposable source, nonunicoherent square',['Start with a two-loop bouquet','Build prime cyclic covers','Missing edges force indecomposability','A circle in the symmetric-product argument'],['Preserve a primitive circle degree throughout the tower.','Choose the covers by a fair schedule.','Proper subcontinua are nowhere dense; the limit is indecomposable.','The forward/reverse construction gives the circle obstruction.']),
'604':('Hereditary unicoherence does not pass to the square',['Two-loop bouquet','Build phase-sensitive covers','Force connected intersections','The symmetric product still fails'],['The same source as m603 answers a different question.','Schedule covers that separate incompatible phases.','At the limit, intersecting subcontinua have connected intersection.','The symmetric-product circle obstruction persists.']),
'649':('Only the pseudoarc survives',['Use the homogeneous-plane classification','Test the two circular cases','Two closed semicircles intersect twice','Nonseparation leaves the pseudoarc'],['Hoehn–Oversteegen give the three possible types.','Both circular cases admit a monotone map onto the circle.','Their inverse images are connected, but intersect in two fibers.','Alexander duality and Mayer–Vietoris give unicoherence.']),
'664':('A subcontinuum of P² with no pseudoarc',['Start with Illanes’s auxiliary continuum','Approximate the marked scalar paths','Synchronize endpoints by parity','Take a connected Hausdorff limit'],['Use the published auxiliary continuum as input.','A finite zero-set graph encodes matching scalar values.','A connecting chain survives the parity test; synchronize twice.','The resulting subcontinuum contains no nondegenerate weakly chainable continuum.']),
'821':('Seven points block elementary factorization',['Build the three middle witnesses','All four chains lift','Try merging two middle witnesses','No open, proper, or retraction first step'],['Upper-set topology on the displayed poset.','A lifts 00 and 10; B lifts 01; C lifts 11.','Different upper and lower incidence rows defeat openness and closedness.','A section would need a middle point incident to all four extremes.']),
'822':('Two captures characterize effective descent',['Begin with K₀(A) = f[A]','Cover the selected fiber','Take a finite subfamily','Effective descent iff K₂(X) = Y'],['Stage zero records the ordinary image.','For each open cover of A ∩ f⁻¹(y), test finite unions.','Require y in the interior of Kⱼ of one such union.','Two successive captures give the exact criterion.']),
'823':('The canonical open-lattice assignment',['An open set U in X','Capture once to form K₁(U)','Take the interior','Test directed whole-fiber covers'],['Input open sets are ordered by inclusion.','A finite subfamily must cover a neighborhood through its image.','U# = int K₁(U) is the maximal possible choice.','Every directed cover of a whole fiber must have a capturing member.']),
'824':('Cut closure detects local homeomorphisms',['Start with the base topology','Form binary cuts of the kernel','Test cut closure','Recover local homeomorphisms'],['The question concerns domains of discrete fibrations.','For each subset A, keep kernel pairs crossing from A to its complement.','No single cut may accumulate on the diagonal.','Local injectivity requires the entire off-diagonal kernel to avoid it too.'])}
P=[(280,470),(1000,470),(410,330),(640,330),(870,330),(280,195),(1000,195)]
E=[(0,2),(1,2),(2,5),(0,3),(3,5),(3,6),(1,4),(4,6)]
def draw(id,t):
 n=id[1:]; label,heads,caps=D[n]; k=min(3,int(t/3.5)); s=Scene(id,label.upper(),t,14);s.head(heads[k]);c=COL
 if n=='821':
  for a,b in E:s.line(P[a],P[b],c[1] if k==1 else c[0],5)
  for j,((x,y),z) in enumerate(zip(P,['L₀','L₁','A','B','C','H₀','H₁'])):
   s.dot(x,y,16,c[2] if k>=2 and j in (2,3) else c[3]);s.text(x,y-34,z,23)
 elif n in ('603','604','649'):
  for j in range(2):
   x=640 if n=='649' else 530+j*220; pts=[(x+110*math.cos(v/24*(math.pi if n=='649' else 2*math.pi)+j*math.pi),337+110*math.sin(v/24*(math.pi if n=='649' else 2*math.pi)+j*math.pi)) for v in range(25)]
   for a,b in zip(pts,pts[1:]):s.line(a,b,c[(j+k)%4],6)
  if n=='649':
   for x in [530,750]:s.dot(x,337,10,c[3])
   s.text(640,481,'Monotone image: circle',26)
  else:
   for j in range(k+1):s.dot(530+j*72,337,8,c[2])
   s.text(640,480,'Schematic graph and cover phases',24)
 elif n in ('512','513'):
  pp=[(218,465),(340,260),(456,389),(580,206),(715,424),(865,238),(1035,465)]
  for j,(a,b) in enumerate(zip(pp,pp[1:])):s.line(a,b,c[2] if j==1 and k<2 else c[0],6)
  for x,y in pp:s.dot(x,y,7,c[1])
  if k>=2:s.text(641,482,'Finite-stage error budget → compatible limit',25)
 elif n=='664':
  for i in range(5):
   for j in range(5):s.dot(420+i*110,188+j*70,6,c[0])
  path=[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,3),(4,3),(4,4)]
  for (a,b),(x,y) in list(zip(path,path[1:]))[:2+2*k]:s.line((420+110*a,188+70*b),(420+110*x,188+70*y),c[2],7)
 else:
  for j in range(3):
   x=365+j*265
   for v in range(3):s.dot(x-42+42*v,324+27*((v+j)%2),9,c[j])
   s.text(x,420,(['Fiber','Finite union','Neighborhood'] if n=='822' else ['Open U','K₁(U)','int K₁(U)'] if n=='823' else ['Kernel E','Binary cuts','Diagonal'])[j],24)
   if j<2:s.arrow((x+65,335),(x+191,335),c[(j+1)%4])
 s.cap(caps[k], 'Diagrammatic proof summary. Scope and credits in the solution README.')
 return s.im
if __name__=='__main__':
 i=sys.argv[1];Path('out').mkdir(exist_ok=True)
 p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','10','-i','-','-c:v','libx264','-preset','ultrafast','-crf','29','-threads','1','-pix_fmt','yuv420p',f'out/{i}-visual-proof.mp4'],stdin=subprocess.PIPE)
 for j in range(140):p.stdin.write(draw(i,j/10).tobytes())
 p.stdin.close();sys.exit(p.wait())
