from render_proof_series import Scene,COL,GREY
import subprocess,sys
from pathlib import Path
DATA=""" 
m67|No universal target detects concordance|Bound the number of target open tests|small Z|large X|A hull of size κ contains every exceptional preimage.|Compare the small-target tests|compact-open|Isbell = splitting|The three function-space topologies agree for each proposed target.|Test the domain against itself|diagonal|strict inclusion|The diagonal separates splitting from Isbell on C(X,X).
m69|Recovering function space topologies|Start with compact-open convergence|compact parameter|function packet|Evaluation becomes jointly continuous on each compact test.|Use compact generation of the domain|compact tests|joint evaluation|The compact parameter gives the closed-projection argument.|Use compact generation again|splitting open|compact-open|Each splitting open is compact-open; the three topologies coincide.
m70|A harmonic fan without compact neighborhoods|Build the sequential fan|vertex|countably many arms|Every neighborhood of the vertex meets every arm.|Select one point from infinitely many arms|transversal|closed discrete|An infinite transversal cannot lie in a compact subset.|Compare neighborhoods and compact sets|infinitely many arms|finitely many arms|No compact set is a neighborhood of the vertex.
m73|A strict specialization pair|Find a two-point target test|p|q|Every open containing q contains p, but not conversely.|Encode opens by indicators|open U|Sierpiński indicator|The indicators transfer compact-open and Isbell tests.|Read the equality|harmonicity|consonance|A strict pair suffices uniformly; the project gives a counterexample without it.
m75|Clopen masks detect consonance|Start with a clopen basis|domain Y|nonindiscrete Z|Choose target points separated by an open test.|Make two-valued maps|clopen mask|two target values|Clopen masks encode finite local tests as continuous maps.|Recover compact witnesses|Isbell tests|compact generators|Equality of the two topologies forces consonance.
m78|One map tests real harmonicity|Separate the two equalities|compact-open = Isbell|Isbell = splitting|Real harmonicity requires both equalities.|Use a common discrete copy|discrete source|identity labeling|When both equalities hold, one presentation satisfies both certificates.|Read the map backwards|return patches|rectangle certificates|Both certificates on a single map imply real harmonicity.
m79|Return patches and real consonance|Choose a clopen return patch|D in source|image p[D]|Pulled-back covers of D have finite subcovers.|Recover a compact generator|finite patch tests|cozero tests|Compact images provide the required generators for Isbell tests.|Lift compact tests to a discrete copy|compact generator|clopen return patch|The converse uses the discrete copy, not a compact source patch.
m80|Cover-and-color concordance|Take a finite packet of labels|family of labels|observations in O(X)|Scott neighborhoods exclude each outside label through a finite list of tests.|Assign one test per outside label|outside labels|finitely many colors|A color records a test on which its label fails.|Recover splitting equality|certificate map|Isbell = splitting|The discrete copy supplies the converse without a separation axiom on X.
m1395|Products preserve asymptotic property C|Encode unavailable covers|finite scales|bad sequences|The obstruction tree records which finite scales fail to admit a cover.|Combine accessible cover blocks|X families|Y families|Product families retain boundedness and the required scale separation.|Close the obstruction tree|product blocks|property C|Block composition gives asymptotic property C for the product.
m1396|An ordinal bound for product dimension|Follow bad increasing scales|X rank α|Y rank β|Each extension of an obstruction lowers its remaining rank.|Budget product layers|outer X step|inner Y steps|A block spends at most β steps before the next outer decrease.|Compose ordinal budgets|product rank|≤ (β+1)α+β|The bound depends only on the two initial countable ordinals.
"""
def draw(i,t):
 r=next(x.split('|') for x in DATA.strip().splitlines() if x.startswith(i+'|'))
 k=min(2,int(t/4)); a,b,c,d=r[2+4*k:6+4*k]
 s=Scene(i,r[1].upper(),t,12);s.head(a)
 x=t-4*k
 if i=='m70':
  for j in range(7):
   e=(280+j*120,220)
   s.line((640,430),e,COL[j%3],4)
   if k or x>j/5:s.dot(e[0],e[1],12,COL[j%3])
  s.dot(640,430,20,COL[2]);s.text(640,479,b+'  /  '+c,29,GREY)
 elif i in ('m1395','m1396','m80'):
  for j in range(4):
   for l in range(j+1):
    px=640+(l-j/2)*180; py=190+j*70
    if j:s.line((px,py),(640+(min(l,j-1)-(j-1)/2)*180,py-70),GREY,2)
    if x>j/5:s.dot(px,py,12,COL[(l+k)%3])
  s.text(640,499,b+'  /  '+c,29,GREY)
 else:
  s.box((170,220,546,431),COL[0]);s.box((734,220,1110,431),COL[1])
  s.arrow((570,326),(705,326),COL[2])
  for j in range(5):
   if x>j*.15:
    s.dot(228+j*64,296+(j%2)*53,12,COL[0]);s.dot(786+j*64,296+(j%2)*53,12,COL[1])
  s.text(360,478,b,25,COL[0]);s.text(920,478,c,25,COL[1])
 s.cap(d);return s.im
if __name__=='__main__':
 i=sys.argv[1]; Path('out').mkdir(exist_ok=True)
 p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','10','-i','-','-c:v','libx264','-preset','ultrafast','-crf','29','-threads','1','-pix_fmt','yuv420p','out/'+i+'-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(120):p.stdin.write(draw(i,n/10).tobytes())
 p.stdin.close();sys.exit(p.wait())
