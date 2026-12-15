import sys,subprocess
from pathlib import Path
from render_proof_series import Scene,COL
D={
825:("Finite convergence capture",["Start with the image","Cover the part of the fiber","Choose a finite union","Apply the next capture test"],["K₀(A) is just f[A].","Use open covers in the original topology.","The union O must capture y in the interior of Kⱼ(O).","n-surjectivity means Kₙ₋₁(X) = Y; test all n for ω-surjectivity."],["A","A ∩ f⁻¹(y)","O","Kⱼ(O)","y"]),
826:("One canonical source",["Build the finite-convergence forest","Evaluate its nodes in Y","Lift from an arbitrary source","Test the canonical evaluation"],["The forest records finite convergence data of Y.","Its evaluation onto Y is always ω-surjective.","Any ω-surjection induces an open surjection between the forests.","A fixed-point deletion test replaces quantifying over arbitrary source spaces."],["finite data","F(Y)","evaluation","Y","Ω test"]),
827:("Separate lifts are not joint lifts",["Prescribe a joint ultrafilter","Test U-3 surjectivity","Compare the prescribed lift","The joint witness is missing"],["The descent test asks for a prescribed simultaneous witness.","The constructed map still passes the U-3 test.","A lift that works separately need not realize that joint ultrafilter.","This map is U-3-surjective but not effective descent."],["local lifts","U-3","joint witness","descent","target"]),
828:("Pullback stability is decisive",["Start with the literal class","Change the base","Detect a failed descent condition","Recover the largest stable subclass"],["The literal formulation has a negative answer.","Test preservation under pullback, not just the original map.","Zero-dimensional Hausdorff base changes suffice to detect failure.","Effective descent is the largest pullback-stable subclass."],["X","Y","X ×ᵧ Z","Z","descent"]),
829:("Discrete fibration is not enough",["A zero-dimensional domain","Check the discrete fibration","Pass to convergence spaces","Local homeomorphism still fails"],["The constructed domain is countable and zero-dimensional.","The topological map satisfies discrete fibration.","Its Conv image also satisfies discrete fibration.","These conditions do not produce open local charts."],["X","Y","Conv X","Conv Y","chart"]),
830:("Two different étale tests",["Fix the map of bases","Pull back to the kernel pair","Recover étale charts from incidences","Distinguish literal monadicity"],["Do not identify the two formulations before checking their definitions.","The kernel-pair version starts with saturated open sets.","An open binary incidence atlas gives the exact kernel-pair criterion.","The literal monadicity criterion uses three open tests instead."],["X","Y","X ×ᵧ X","binary atlas","three tests"]),
831:("Gluing on a fixed Stone space",["Represent the convergence data","Take closed slices","Check their overlap","Glue to recover effective descent"],["One fixed Stone space carries the relevant data.","Restrict to closed slices before asking for compatibility.","Lifts alone do not ensure the slices agree and glue.","The exact PrTop test requires closed-slice gluing."],["Stone space","slice A","slice B","overlap","glued"]),
832:("The half-line probe",["Fix an App contraction","Form the relative dependent product","Test numerical transitivity","Recover exponentiability"],["Use the extended half-line as a single probe.","Take its explicit dependent product along the map.","The numerical convergence of that product must be transitive.","For this probe, the transitivity test is necessary and sufficient."],["contraction","[0, ∞]","probe product","transitivity","exponentiable"]),
833:("Weighted two-edge lifting",["Fix two adjacent threshold edges","Lift from their endpoints","Require one common middle point","Control both weights approximately"],["Threshold convergence gives a weighted two-edge demand.","Independent lifts may choose different points in the middle fiber.","Test simultaneous lifts, not the two edges in isolation.","Surjectivity plus the approximate weighted test characterizes App descent."],["x₀","x₁","x₂","r","s"]),
834:("Uniform two-edge lifting",["Choose a source entourage E","Choose a target entourage F","Lift an adjacent F-chain","Use a shared middle lift"],["Start with any symmetric entourage E in the source.","Choose a symmetric F in the target small enough for the test.","Both consecutive F-edges must lift into E together.","Together with surjectivity, shared-middle lifting is equivalent to descent."],["y₀","y₁","y₂","E","F"])
}
def draw(n,t):
 title,heads,caps,lab=D[n];k=min(3,int(t/3));s=Scene('m'+str(n),'CATEGORICAL TOPOLOGY',t,12);s.head(heads[k])
 a=(245,225);b=(640,225);c=(1035,225);d=(355,435);e=(925,435)
 if n in (827,833,834):
  for j,p in enumerate([a,b,c]):s.dot(*p,14,COL[j]);s.text(p[0],p[1]-44,lab[j],28,COL[j])
  for p,q in [(a,b),(b,c)]:s.arrow((p[0]+20,p[1]),(q[0]-22,q[1]),COL[0])
  if k:
   pts=[(245,450),(540 if k==1 else 640,450),(740 if k==1 else 640,450),(1035,450)]
   if k>=2 and n==827:pts[1]=(540,450);pts[2]=(740,450)
   for p in pts:s.dot(*p,12,COL[2])
   for p,q in [(pts[0],pts[1]),(pts[2],pts[3])]:s.arrow((p[0]+18,p[1]),(q[0]-18,q[1]),COL[2])
   s.text(640,515,"two middle lifts" if pts[1]!=pts[2] else "one common middle lift",27,COL[2])
 elif n in (828,829):
  for j,p in enumerate([a,c,d,e]):s.dot(*p,12,COL[j]);s.text(p[0],p[1]+40,lab[j],27,COL[j])
  for ix,(p,q) in enumerate([(a,c),(d,e),(d,a),(e,c)]):
   if ix<=k:s.arrow((p[0]+20,p[1]-10),(q[0]-24,q[1]-10),COL[ix])
  if k==3:s.text(640,337,lab[4],33,COL[4])
 else:
  pts=[a,b,c,e,d]
  for j,p in enumerate(pts):
   if j<=k+1:s.dot(*p,13,COL[j]);s.text(p[0],p[1]+40,lab[j],26,COL[j])
  for j,(p,q) in enumerate(zip(pts,pts[1:])):
   if j<=k:s.arrow((p[0]+(22 if p[0]<q[0] else -22),p[1]-12),(q[0]+(-24 if p[0]<q[0] else 24),q[1]-12),COL[j])
  s.text(640,345,title,32)
 s.cap(caps[k],"Schematic proof diagram; see the written solution for the full argument.")
 return s.im
if __name__=='__main__':
 i=sys.argv[1];n=int(i[1:]);Path('out').mkdir(exist_ok=True)
 p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','8','-i','-','-c:v','libx264','-preset','ultrafast','-crf','30','-threads','1','-pix_fmt','yuv420p',f'out/{i}-visual-proof.mp4'],stdin=subprocess.PIPE)
 for j in range(96):p.stdin.write(draw(n,j/8).tobytes())
 p.stdin.close();sys.exit(p.wait())
