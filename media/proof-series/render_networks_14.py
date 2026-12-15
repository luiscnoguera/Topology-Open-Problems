from render_proof_series import Scene,COL,GREY
from pathlib import Path
import subprocess,sys,math
D={
'm53':('P54 / Regularity fails',['Compress singleton tests by cylinders','Recover compact-open sequences','Apply Schröder’s counterexample'],['A countable cylinder basis compresses all local constancy tests.','A convergent sequence with its limit forms the compact test for any failure.','The greatest splitting topology is the sequentialized compact-open topology, not regular.']),
'm54':('P55 / Tychonoffness fails',['Start with a discrete target','Transfer the function-space topology','Read the separation obstruction'],['The target N is discrete, hence completely regular and Hausdorff.','For the Baire domain, finite rectangle tests recover compact-open sequentialization.','Schröder’s space is nonregular; therefore it cannot be Tychonoff.']),
'm71':('P72 / No compact countable outer base',['Take any compact K through p','Pick outside the supported arms','Remove the selected transversal'],['A compact set can meet only finitely many arms away from p.','From each proposed neighborhood select a point on a new arm outside K.','The transversal is closed discrete; its complement defeats the proposed outer base.']),
'm72':('P73 / No q-point at the fan vertex',['Start with proposed neighborhoods','Select one point on each arm','Delete the selected range'],['Every neighborhood of p contains a tail on every arm.','Pick the nth point from the nth neighborhood on the nth arm.','A neighborhood of p avoids the range, and isolated points cannot be cluster points.']),
'm76':('P77 / Corecompactness detects concordance',['Encode a moving evaluation','Pull the splitting test back','Recover a finite cover test'],['Use the target Y × S to encode both the evaluation point and open-set membership.','Isbell openness of the moving test gives joint evaluation for every target.','At x in U, the resulting local condition is V way below U: corecompactness.']),
'm77':('P78 / Compact neighborhoods detect harmonicity',['Begin with a compact generator','Saturate the generator','Use its interior for evaluation'],['Consonance provides K inside U; every open superset of K passes the Isbell test.','Intersect all open supersets of K. A finite subcover of K also covers its saturation.','The compact saturation contains a neighborhood of x; compact-open evaluation follows.']),
'm81':('P82 / Essential covers lift compacta',['Enlarge the essential incidences','Use ambient interiors on compact tests','Refine by finitely many closed pieces'],['Add x to each label in a minimal finite family whose union contains x in its interior.','A Fréchet diagonal gives a punctured compact neighborhood covered in the ambient interior.','Finite closed refinements yield one point-countable cfp-network and a compact-covering s-image.']),
'm82':('P83 / Columns defeat synchronization',['Model exceptional sets','Choose a column for countably many labels','Delete one witness per label'],['An exceptional set has compactly bounded column support and is finite per column.','Choose a column a avoiding isolated projections of all the candidate labels.','Off-column witnesses accumulate only at a; deleting them kills the labels but leaves the convergent column.'])}
def draw(i,t):
 title,heads,caps=D[i]; k=min(2,int(t/4)); phase=t-4*k
 s=Scene(i,title.upper(),t,12);s.head(heads[k])
 if i in ('m71','m72'):
  p=(640,445)
  for j in range(7):
   end=(220+j*140,210)
   col=COL[0] if i=='m71' and j<2 else GREY
   s.line(p,end,col,2)
   for q in range(1,7):
    x=int(p[0]+(end[0]-p[0])*q/6); y=int(p[1]+(end[1]-p[1])*q/6)
    pick=(k>0 and q==2+j%4 and (j>=2 or i=='m72'))
    s.dot(x,y,13 if pick else 5,COL[1] if pick else col)
  s.dot(*p,17,COL[2]);s.text(640,492,'p',30,COL[2])
 elif i=='m82':
  for j in range(8):
   x=262+j*105; col=COL[0] if j==4 else GREY
   s.line((x,225),(x,460),col,2)
   for q in range(5):
    y=240+45*q;s.dot(x,y,13 if k and j!=4 and q==(j%5) else 7,COL[1] if k and j!=4 and q==j%5 else col)
  s.text(682,498,'column a',27,COL[0])
 elif i in ('m76','m77','m81'):
  for j in range(3):
   z=(200+75*j,190+40*j,1080-75*j,465-26*j)
   s.box(z,COL[j])
  s.dot(641,353,15,COL[2])
  labs={'m76':['open U','compact family test','x in V ≪ U'],'m77':['open U','saturation of K','compact K'],'m81':['ambient open W','interior of a finite union','compact test'] }[i]
  for j,l in enumerate(labs):s.text(390+228*j,510,l,22,COL[j])
 else:
  for row in range(4):
   for j in range(row+1):
    x=640+(j-row/2)*190;y=182+row*81
    if row:s.line((x,y),(640+(min(j,row-1)-(row-1)/2)*190,y-81),GREY,2)
    s.dot(x,y,12,COL[0] if j==0 else COL[1])
  s.text(640,499,'Baire cylinders' if i=='m53' else 'Discrete target N',28,COL[2])
 s.cap(caps[k]);return s.im
if __name__=='__main__':
 i=sys.argv[1];Path('out').mkdir(exist_ok=True)
 p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','8','-i','-','-c:v','libx264','-preset','ultrafast','-crf','29','-threads','1','-pix_fmt','yuv420p','out/'+i+'-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(96):p.stdin.write(draw(i,n/8).tobytes())
 p.stdin.close();sys.exit(p.wait())
