from render_proof_series import Scene,COL,GREY
from pathlib import Path
import subprocess,sys,math
DATA={
1359:('Two squares test hereditary classes',[('Start with a hereditary non-P space','X has no positive-dimensional closed P-subspace.'),('Square once, then again','Levin’s one-dimensional closed witness embeds into X⁴.'),('Use the first failed square','Either X² fails, or X² qualifies and (X²)² fails. This also refutes product closure.')]),
1360:('Singular heights split hereditary behavior',[('A one-dimensional subspace avoids the singular fibers','On the ordinary-height graph, projection retains a one-dimensional P-subspace.'),('Resolve each singular height in one coordinate','An oscillating coordinate has cluster set H; every other coordinate stays fixed.'),('Recover H from every positive-dimensional compactum','A nontrivial component lies in a singular fiber or crosses a height and contains that entire fiber.')]),
1361:('A triple-product witness forces a failed square',[('Levin produces a closed one-dimensional K in X³','The product of three copies contains K even though X is hereditarily infinite-dimensional.'),('Fix a fourth coordinate','K × {x₀} is closed in X⁴, so the relevant hereditary class excludes X⁴.'),('Read the two successive squares','From X to X² to X⁴, the first failing arrow provides the counterexample.')]),
1363:('One-dimensional subspace, infinite-dimensional compacta',[('Distinguish a subspace from a compact subspace','The graph retains a one-dimensional subspace, not a one-dimensional compact witness.'),('Trace the height image of a component','A positive-dimensional compactum contains a nontrivial component. Its Cantor coordinate is fixed.'),('Close up the singleton fibers','A varying height meets a singular level; closure recovers H. A constant height stays in a single H fiber.')]),
1367:('Compress essential trees without losing rank',[('Encode each finite disjoint family','A is the union of the closed sets; B is the complement of their disjoint neighborhoods.'),('Recover a family from a binary separator','Intersect G with each original neighborhood and add H to the distinguished piece.'),('Essential families avoid collisions','Two equal codes permit disjoint Urysohn levels. Essential trees retain their ordinal rank.')]),
1368:('Binary tests already see the infinite rank',[('Compare binary and unrestricted tests','Binary systems are among the unrestricted systems, giving one direction.'),('Recover the original disjoint neighborhoods','Use the binary separator and disjoint original neighborhoods to recover the same covered union.'),('Compare ranks in both directions','The compression is injective on essential families. The two ordinal ranks are equal.')]),
1371:('From inductive rank to unrestricted cover rank',[('Separate along lower-rank boundaries','Take a countable base whose boundaries have smaller inductive rank.'),('Strip out the boundaries','The remaining base traces are clopen; the whole space is countable-dimensional by induction.'),('Apply the credited comparison','Fedorchuk identifies inductive ranks; Theorem 9 compares the unrestricted covering rank.')]),
1372:('Use every finite arity, not just one',[('Recover a zero-dimensional remainder','Removing the countably many smaller-rank boundaries leaves clopen base traces.'),('Recover the inductive identity','On a countable-dimensional compact metric space, Indₘ equals Ind by Fedorchuk.'),('Transfer to every finite covering arity','The chapter comparison gives dimₘ X ≤ Ind X for every m ≥ 3.')]),
1373:('Adjacent inductive arities agree',[('Split the ordinal and undefined cases','Ordinal Ind gives the countable-dimensional case; otherwise monotonicity forces undefined ranks.'),('Apply the same theorem at adjacent arities','Each Indₘ is identified with Ind on the countable-dimensional compact metric space.'),('The two comparisons meet in the middle','Indₘ = Ind = Indₘ₊₁, also with the extended-rank conventions.')]),
1374:('Classical Ind equals unrestricted Ind',[('Decompose by smaller-rank boundaries','In the ordinal case, the clopen remainder and the boundaries give countable dimension.'),('Use Fedorchuk at unrestricted arity','The published identity applies to countable-dimensional compact metric spaces.'),('Include both edge cases','Undefined Ind forces undefined unrestricted rank by monotonicity; the empty space has rank −1.')])}
def draw(i,t):
 title,st=DATA[i];k=min(2,int(t/4));s=Scene('m'+str(i),title.upper(),t,12);s.head(st[k][0]);u=(t%4)/4
 if i in (1359,1361):
  for j,label in enumerate(('X','X²','X⁴')):
   x=330+j*315;s.box((x-100,240,x+100,455),COL[j]);s.text(x,275,label,38,COL[j])
   if j<2:s.arrow((x+110,350),(x+198,350),COL[j])
   if j==2 and k:
    s.line((x-66,405),(x-66+132*u,330),COL[1],8);s.text(x,429,'closed K',23,COL[1])
 elif i in (1360,1363):
  for j in range(5):
   x=350+j*142;s.line((x,208),(x,482),GREY,3)
   for n in range(7):
    y=222+39*n
    if (j,n)!=(2,3):s.dot(x,y,5,COL[0])
  x=634;y=339
  if k==0:s.arrow((x,476),(x,365),COL[0])
  else:
   for n in range(int(26*u)+1):
    a=n*.87;s.dot(x+95*math.cos(a),y+44*math.sin(a),5,COL[1])
   s.text(889,358,'singular fiber H',26,COL[1])
 elif i in (1367,1368):
  for j in range(3):
   x=293+j*310;s.box((x,245,x+170,447),COL[j]);s.box((x+45,309,x+125,371),COL[j]);s.text(x+85,404,'O'+str(j+1),25,COL[j])
   if k:s.arrow((x+85,309),(x+85,265),COL[j],5)
  if k:s.line((378,264),(998,264),COL[1],5)
  if k==2:s.text(640,492,'same union  •  same essential rank',30,COL[1])
 else:
  if k<2:
   for j in range(6):
    x=290+j*140;s.box((x,257,x+194,450),COL[0] if k==0 else GREY)
    if k:s.line((x,263),(x,438),COL[2],5)
   s.text(645,494,'lower-rank boundaries' if k==0 else 'clopen traces on the remainder',28,COL[2])
  else:
   labels={1371:['dim∞','Ind'],1372:['dimₘ','Ind'],1373:['Indₘ','Ind','Indₘ₊₁'],1374:['Ind','Ind∞']}[i]
   for j,b in enumerate(labels):
    x=640+300*(j-(len(labels)-1)/2);s.box((x-100,275,x+100,420),COL[j]);s.text(x,345,b,48,COL[j])
    if j:s.text(x-150,345,'≤' if i<1373 else '=',40,COL[2])
 s.cap(st[k][1]);return s.im
if __name__=='__main__':
 i=int(sys.argv[1].lstrip('m'));Path('out').mkdir(exist_ok=True)
 p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','10','-i','-','-c:v','libx264','-preset','ultrafast','-crf','29','-threads','1','-pix_fmt','yuv420p','out/m'+str(i)+'-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(120):p.stdin.write(draw(i,n/10).tobytes())
 p.stdin.close();sys.exit(p.wait())
