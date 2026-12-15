from render_proof_series import Scene,COL,GREY,WHITE
import sys,subprocess
D={
'm34':('Double-star compactness','star',[
 ('Split the cylinder patterns','root on J|three disjoint petals','Close J under finite blockers; outside J, choose disjoint petals.'),
 ('Realize one center for each root','center xᵣ|petal cylinder|target cylinder','A petal avoids any given finite support, so the cylinders can meet.'),
 ('Choose finitely many roots','compact product K|finitely many roots|double-star cover','The root cylinders cover K; compactness makes the centers finite.')]),
'm48':('The restricted Niemytzki plane','tangent',[
 ('Measure a tangent neighborhood','boundary y|interior p|sᵧ(p) < r','The tangent disk of radius r is described by the score inequality.'),
 ('Extract closed layers','scores bounded below|closed layers Fₙ|Fₙ covers X','A closed discrete star witness yields the delta-set condition.'),
 ('Choose points in dyadic bins','bin representative|chosen dense point|tangent disk','Control the heights to hit every boundary point without accumulating.')]),
'm52':('The greatest splitting topology','blocks',[
 ('Choose all neighborhood blocks','f ∈ U|every simultaneous choice|blocks Rᵢ','A block requires g[Vᵢ] to stay within the selected open W.'),
 ('Intersect finitely many blocks','R₁|R₂|intersection ⊂ U','The open test requires a finite intersection contained in U.'),
 ('Realize a failure by one new point','isolated labels|finite block traces|limit label f','If every finite trace meets the complement, a prime space detects failure.')]),
'm55':('Equivalent parameter classes','profiles',[
 ('Compare rectangular closure steps','single space X|saturate Dₓ|class A','Each side must contain the other side’s first step after saturation.'),
 ('Record bad open profiles','label partition|open unions Q|evaluation fails','A topology fails admissibility if it lies in some bad profile.'),
 ('Require mutual cofinality','bad profiles of X|inclusion both ways|bad profiles of A','Mutual containment of profiles matches all admissibility failures.')]),
'm56':('A universal test space','blocks',[
 ('Recover unrestricted closure','chosen rectangles|finite traces|prime-space witness','Adding one nonisolated point realizes every unrestricted closure step.'),
 ('Test splitting on X','D(B)|iterate Dₓ|contain D(B)','This inclusion for every B makes the two splitting topologies agree.'),
 ('Test a bad centered filter','open cells away from f|filter unions open|rectangle still fails','This partition criterion separately detects every admissibility failure.')]),
'm57':('When the splitting space is in its class','interval',[
 ('Fix a candidate topology t','(M,t)|class A|upper family Sₜ','Require (M,t) in A and make every joint family pull back t-opens.'),
 ('Hit every missing open','non-t-open U|witness family Hₜ(U)|pick in A','For each missing open, a joint family must pull it back to a nonopen set.'),
 ('Recover exactly t','t-opens survive|other subsets fail|greatest splitting = t','The interval and its hitting constraints give both directions.')]),
'm58':('Admissibility by the identity label','interval',[
 ('Test the identity label','(M,t)|identity|evaluation','Require that evaluation for the identity has the local rectangle property.'),
 ('One label excludes extra opens','missing open U|identity preimage U|nonopen','Since (M,t) lies in A, identity witnesses all missing opens at once.'),
 ('Pull rectangles back','continuous label|local rectangle|joint evaluation','Every continuous label now evaluates jointly: no extra hitting tests.')]),
'm64':('A locally finite target counterexample','retract',[
 ('Start from discrete natural numbers','discrete N|N plus S|collapse S to 0','Postcomposition by inclusion and retraction detects the same subspace topologies.'),
 ('Check local finiteness','each n: {n}|p: {p}|q: {p,q}','Each point has a finite open neighborhood in the enlarged target.'),
 ('Transport the published separation','Isbell on N|strict separation|greatest splitting on N','If the topologies agreed upstairs, their pullbacks to N would agree.')]),
'm65':('An Alexandrov target counterexample','retract',[
 ('Construct the enlarged target','discrete N|disjoint union S|retract onto N','Send both points of the Sierpinski component to the discrete point 0.'),
 ('Exhibit least open neighborhoods','n: {n}|p: {p}|q: {p,q}','A least open neighborhood at each point proves the Alexandrov condition.'),
 ('Pull back the two topologies','Isbell|continuous postcomposition|greatest splitting','Agreement on the enlarged target would imply agreement on N, a contradiction.')]),
'm66':('Containing Sierpinski is not enough','retract',[
 ('Keep a Sierpinski component','p|open singleton {p}|q','The two-point component is an actual Sierpinski subspace of N plus S.'),
 ('Keep discrete N as a retract','N embeds|N plus S|S collapses to 0','The retraction is continuous because the components form a disjoint sum.'),
 ('Transfer failure from the retract','known gap on N|pullback|gap upstairs','Both function-space topologies restrict exactly to their versions on N.')])
}
def draw(i,t):
 topic,rows=D[i][:1][0],D[i][2]; kind=D[i][1]; k=min(int(t/5),2);h,labs,cap=rows[k]; labs=labs.split('|'); s=Scene(i,topic.upper(),t,15);s.head(h)
 xs=(220,640,1060); y=342
 if kind=='tangent':
  s.line((95,485),(1185,485),GREY,3)
  for j,x in enumerate(xs):
   r=110 if k==0 else 65+12*j
   s.d.ellipse((x-r,485-2*r,x+r,485),outline=COL[j],width=4)
   s.dot(x+18,485-r,9,WHITE)
 elif kind in ['blocks','profiles','interval']:
  for j,x in enumerate(xs):
   s.box((x-126,230,x+126,444),COL[j],('#17222f' if j==k else None))
   for a in range(3):
    s.box((x-90+15*a,255+20*a,x+24+18*a,325+21*a),COL[(a+j)%3] if a==k else GREY)
   if j<2:s.arrow((x+129,y),(xs[j+1]-133,y),GREY)
 elif kind=='star':
  for j in range(3):
   x=220+420*j
   for a in range(3):
    q=(x-70+70*a,280+30*(a%2));s.line((x,410),q,COL[j],3);s.dot(*q,19,COL[a])
   s.dot(x,410,24,COL[j])
 else:
  for j,x in enumerate(xs):
   s.box((x-115,228,x+115,430),COL[j])
   for a in range(3):s.dot(x-67+67*a,335-33*(a%2),21,COL[(a+j)%3])
   if j<2:s.arrow((x+120,y),(xs[j+1]-122,y),GREY)
 for j,(x,l) in enumerate(zip(xs,labs)):
  if (t%5)>.2*j:s.text(x,535,l,24,COL[j])
 s.cap(cap);return s.im
if __name__=='__main__':
 i=sys.argv[1];p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','10','-i','-','-an','-c:v','libx264','-preset','ultrafast','-crf','28','-threads','2','-pix_fmt','yuv420p','out/'+i+'-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(150):p.stdin.write(draw(i,n/10).tobytes())
 p.stdin.close(); sys.exit(p.wait())
