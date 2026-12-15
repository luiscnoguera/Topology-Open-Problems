from render_proof_series import Scene,COL,GREY,WHITE
import sys,subprocess
# Each row specifies the objects at successive steps, not just the conclusion.
D={
'm3':('Cleaving an ordered space',[('Mark the visible sides',['x₁','x₂','p'], 'A visible side has a countable cofinal or coinitial sequence.'),('Color the directed pairs',['sources','collision p','targets'],'Each color has only discrete common limits of its two sides.'),('Separate with real coordinates',['Urysohn functions','coordinate product','disjoint images'],'Discrete common limits are repaired in countably many stages.')]),
'm4':('Dividing by open sets',[('Color source–target pairs',['source','color i','target'],'A divisor assigns each pair a set containing its source but not its target.'),('Inspect the target closure',['ordinary source','exceptional source','target closure'],'Only sources in the target closure require repair.'),('Repair each discrete piece',['disjoint neighborhoods','decreasing unions','open divisor'],'Their intersection is the exceptional piece, containing no target.')]),
'm5':('Real cleavability',[('Collapse convex components',['interval C₁','singleton','interval C₂'],'The ordered quotient has clopen cuts between distinct components.'),('Code the quotient',['clopen cut','binary prefix','real label'],'A countable code separates the desired opposite colors.'),('Reinsert the intervals',['gap for C₁','unchanged label','gap for C₂'],'Countably many nonsingleton components can be given room in the real line.')]),
'm9':('Perfect GO-spaces and SH',[('Assume the Souslin hypothesis',['perfect mL GO','Lindelöf + perfect','ccc ordered case'],'Perfection gives hereditary Lindelöfness, hence ccc; apply SH.'),('If a Souslin line exists',['Souslin line','compact completion','nonseparable LOTS'],'Completing the order preserves countable cellularity and nonseparability.'),('Recover the reverse implication',['first countable','hereditarily Lindelöf','monotonically Lindelöf'],'Gruenhage supplies monotone Lindelöfness: the assertion is equivalent to SH.')]),
'm10':('Hereditary monotone Lindelöfness',[('Use the hereditary assumption',['subspace Y','Lindelöf Y','countable cellularity'],'The whole GO-space is also monotonically Lindelöf.'),('Build the reverse example',['Souslin line','compact completion','subspace Y'],'Every subspace remains first countable and Lindelöf.'),('Apply the covering theorem',['first countable GO','Lindelöf','mL on every Y'],'Gruenhage gives the hereditary property, while the completion is nonseparable.')]),
'm11':('Completing a Souslin line',[('Complete the order',['original points','missing cut','new endpoint'],'Add the missing cuts and endpoints to form a compact LOTS.'),('Keep the obstruction',['dense original line','ccc persists','not separable'],'First countability lets any countable dense set descend to the original line.'),('Pass to subspaces',['compact completion','subspace Y','monotone refinement'],'Subspaces are Lindelöf and first countable; use Gruenhage’s theorem.')]),
'm13':('Monotone Lindelöfness passes down',[('Use the perfect topology',['open U','closed F₁','closed F₂ …'],'An Fσ open subspace of a Lindelöf space is Lindelöf.'),('Restrict the ordered base',['GO-space X','subspace Y','convex neighborhoods'],'Perfection gives Gδ points and countable convex local bases.'),('Rebuild the refinement',['first countable Y','Lindelöf Y','mL Y'],'Gruenhage’s theorem gives a monotone refinement on each subspace.')]),
'm17':('Lexicographic triples off the diagonal',[('Split each real into three',['(r,0)','(r,1)','(r,2)'],'The middle point is isolated. Uncountably many such points forbid separability.'),('Cover distinct projections',['first projection ≤ a','rational gap a < b','second projection ≥ b'],'Countably many compact rectangles cover all distinct first coordinates.'),('Approach a same-fiber pair',['left endpoint','middle point','right endpoint'],'An outer point can be approached from outside its fiber; add endpoint pairs.')]),
'm18':('Countable cuts detect density',[('Cut at a point or jump',['u','a ≤ b','v'],'The open rectangle crosses a cut with no point strictly between a and b.'),('Select countably many cuts',['off-diagonal D','Lindelöf selection','endpoints E'],'The cut rectangles and their swaps cover the off-diagonal.'),('Hit every convex open set',['u in V','a in V','v in V'],'Include the countably many isolated points. The resulting set is dense.')]),
'm1606':('Coarse ball bases from a norm matrix',[('Encode a ball by one column',['row p','f(p) = d(p,c) − r','row q'],'The pair inequalities characterize a distance column up to its negative infimum.'),('Look for an uncovered limit',['row p₁','row p₂','row p₃ …'],'A fast Cauchy branch nonnegative in every column gives an uncovered point.'),('Look for local accumulation',['column i₁','column i₂','column i₃ …'],'Distinct balls approach a branch limit, violating local finiteness.')])
}
def draw(i,t):
 topic,stages=D[i]; k=min(2,int(t/5)); phase=t-5*k
 title,pts,cap=stages[k]; s=Scene(i,topic.upper(),t,15);s.head(title)
 xs=[238,640,1042]; y=358
 if i in ['m17','m18','m3','m4','m5','m11','m13']:
  s.line((110,y),(1170,y),GREY,2)
  for x in range(130,1170,35):s.line((x,y-4),(x,y+4),GREY,1)
 if i=='m17' and k==1:
  for a in range(3):
   s.box((435+50*a,170+30*a,670+50*a,275+30*a),COL[a])
 elif i=='m18':
  s.box((159,295,1120,424),COL[2])
 elif i=='m1606':
  for a in range(3):
   for b in range(3):
    s.box((480+a*100,166+b*44,576+a*100,206+b*44),COL[a] if a==b else GREY)
 for j,(x,label) in enumerate(zip(xs,pts)):
  if phase<.32*j:continue
  if j and i not in ['m17','m18']:s.arrow((xs[j-1]+38,y),(x-35,y),GREY)
  s.dot(x,y,25 if i!='m17' or j!=1 else 38,COL[j]);s.text(x,447,label,23,COL[j])
 s.cap(cap); return s.im
if __name__=='__main__':
 i=sys.argv[1]; p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','12','-i','-','-an','-c:v','libx264','-preset','ultrafast','-crf','27','-threads','2','-pix_fmt','yuv420p','out/'+i+'-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(180): p.stdin.write(draw(i,n/12).tobytes())
 p.stdin.close();sys.exit(p.wait())
