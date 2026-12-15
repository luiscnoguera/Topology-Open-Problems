from render_proof_series import Scene,COL,GREY
import subprocess,sys
from pathlib import Path
DATA="""
m1398|Proper Nagata target|Choose a separated net|X|Z|Compact closed balls in X contain only finitely many net points.|Build nested colored covers|earlier set|absorbing set|Enlarge each cover member to absorb intersecting earlier members of its color.|Read the first shared level|first common level|finite balls|Two of n+2 witnesses have the same color. Nesting gives Nagata N2; the target stays proper.
m1399|Integer metric for asymptotic dimension|Record first co-membership|x|y|The first level sharing a cover member defines a new integer distance.|Separate the blocks at level k|one color|separated blocks|Same-color blocks have new diameter at most k and separation at least k.|Compare both distance scales|old metric|integer metric|Uniform controls in both directions recover the coarse characterization, not topological equivalence.
m1403|The matrix-unit cube|Build the idempotent cube|diagonal coordinates|Cantor index set|All diagonal tuples form the maximal Clifford semigroup.|Insert one off-diagonal unit|e12 at i|zero elsewhere|The off-diagonal coordinate forces all other coordinates to vanish.|Test one coordinate|isolated marker i|isolated marker j|Uncountably many disjoint open singleton markers refute transfer of ccc and separability.
m1404|Finite Haar capacity forces ccc|Cover a group fiber|H_e|finitely many translates|Compactness gives a finite translate cover; it persists on nearby lower fibers.|Meet finitely many idempotents|e_1,…,e_(n+1)|common lower fiber|Second countability lets an oversized class share a neighborhood test and a translate count.|Pack traces into one group|each mass >= 1/n|total mass 1|Disjoint traces would exceed Haar mass one, so every countable-label class is finite.
m1405|Split cuts and sparse group markers|Order the cut space|strict cut|weak cut|The Lawson idempotent chain is hereditarily separable.|Place an involution at each weak cut|p_i|g at coordinate i|Each group fiber has at most two elements, and the g-coordinate marks a single point.|Read the isolated markers|one marker per real|nonseparable S|Even hereditary separability of the idempotents and groups does not pass to S.
m1406|Sparse partial maps and a full cube|Split the inverse monoid product|total permutations|sparse rank one|The unit tuples form a clopen cube. Nonunit tuples have at most one nonzero entry.|Test commutation|diagonal atoms|zero accumulation|Commuting with all singleton diagonal tests forces idempotence. The centralizer is scattered.|Compare compact classes|small centralizer|full cube|The sparse centralizer has all six listed properties; the clopen cube obstructs each transfer.
m1410|Two compact steps in the ordinal plank|Remove the right edge below the top|finite rows A|corner c|Countable sets in the lower rows have bounded first coordinates; their closures are compact.|Try one compact witness|bounded strip|corner beyond it|A compact set has bounded lower-row coordinates, so its intersection with A cannot approach c.|Take two compact steps|vertical limits|top row|First reach the noncorner top points, then reach c along the compact top row.
"""
def draw(i,t):
 r=next(x.split('|') for x in DATA.strip().splitlines() if x.startswith(i+'|'))
 k=min(2,int(t/4)); a,b,c,d=r[2+4*k:6+4*k]
 s=Scene(i,r[1].upper(),t,12); s.head(a)
 n=min(8,1+int((t-4*k)*4))
 if i=='m1410':
  for j in range(6):
   for l in range(8):
    s.dot(240+l*104,210+j*42,8,COL[(k+j)%3] if l<n or j==0 else GREY)
  s.dot(1130,210,15,COL[2]); s.line((215,210),(1130,210),COL[2],3)
  if k==1:s.box((215,239,794,442),COL[0])
  if k==2:s.arrow((850,210),(1100,210),COL[2])
 elif i in ('m1398','m1399','m1404'):
  for j in range(3):
   x=190+300*j
   s.box((x,215,x+260,445),COL[j])
   if k!=2:s.box((x+33,247,x+217,403),COL[(j+1)%3])
   for z in range(n):s.dot(x+43+z*25,315+(z%2)*31,9,COL[j])
 else:
  for j in range(4):
   for z in range(8):
    x,y=220+120*z,223+j*55
    s.box((x-19,y-18,x+19,y+18),COL[0] if j==0 else GREY)
    if j==0 or (z==j+k and z<n):s.dot(x,y,11,COL[2] if j else COL[0])
 s.text(365,485,b,25,COL[0]);s.text(925,485,c,25,COL[2]);s.cap(d);return s.im
if __name__=='__main__':
 i=sys.argv[1]; Path('out').mkdir(exist_ok=True)
 p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','10','-i','-','-c:v','libx264','-preset','ultrafast','-crf','29','-threads','1','-pix_fmt','yuv420p','out/'+i+'-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(120):p.stdin.write(draw(i,n/10).tobytes())
 p.stdin.close();sys.exit(p.wait())
