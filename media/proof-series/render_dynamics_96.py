from render_proof_series import *

D=35
DATA={
1066:("Near-return phases test weak mixing","phase",["Record the rational shifts whose translated tilings nearly coincide.","Constrain the phase difference modulo integers in each finite trial.","Compactness recovers one nonzero frequency if all trials succeed."],"The continuous phase extends to the hull and supplies the eigenfunction.","For a noncompact hull, use shared open balls instead of a uniform distance threshold."),
1069:("A graded quiver detects the spectrum","graded",["Use degree-zero function loops and translation loops graded by q.","Moving a function past Uq translates it: Uq f = αq(f) Uq.","A scalar commutation phase for every degree recovers the eigenfunction equation."],"Comparison in degree q recovers exactly the topological eigenfrequencies.","Rational translations are dense; continuity extends the equation to every translation."),
1141:("No joint continuity after Stone lifting","stone",["Start with the separately continuous binary example of Mykhaylyuk and Pol.","Clopen lifts on the first side recover each binary section.","The compact second Stone space projects onto the original compact factor."],"Every basic product rectangle still sees both binary values.","The dense Baire lift and the compact lift are both extremally disconnected."),
1142:("Detect Namioka from open-set rows","rows",["Low and high rational cuts determine one continuous function per row.","The finite obstruction test forces all pointwise ultralimits to remain continuous.","On a small open set, forbid any one row from making a large jump."],"A dense intersection of small-oscillation opens gives the Namioka property.","Uniform oscillation bounds survive pointwise closure; compact fibers give the converse."),
1143:("A Boolean test for co-Namioka","dyadic",["Split each Boolean cell into its two children as the dyadic scale refines.","A good ultrafilter picks nearby indices for nearby parameter points.","Refine a nonzero condition until each parameter meets only two neighboring cells."],"The adjacent-cell condition controls oscillation uniformly in the compact parameter.","Availability of good ultrafilters preserves the Baire hypothesis."),
1155:("Finite lists test the Grothendieck property","lists",["Two finite lists mimic probabilities and approximately agree on the tests due so far.","At each row there is still a positive mass gap on a new disjoint open set.","Compactness upgrades finite collections of tests to all tests due in the row."],"A persistent disjoint-open mass gap obstructs weak convergence.","The open/closed tests force weak-star convergence of the differences."),
1159:("Random signs separate gr and ncs","signs",["Average independent signs on blocks of n² distinct points.","The squared fluctuation on any continuous test is bounded by a constant over n².","Avoid the null exception sets for the dense family. The sign witness still reads one."],"Under CH the numbers agree; the random model has ncs < gr.","The random-sign lower bound cov(N) ≤ gr holds for arbitrary compact Hausdorff K."),
1160:("Random signs separate gr and p","signs",["Average independent signs on disjoint blocks with n² points.","Probabilities of large deviations are summable for each continuous test.","Below cov(N), one sign configuration works for the dense family of tests."],"Under CH gr = p; in the random model p = ℵ₁ < gr = ℵ₂.","The bounded sign witness separates weak convergence from weak-star convergence."),
1161:("Independent branches in a Boolean algebra","branch",["Split each old cell while leaving infinitely many prescribed witnesses on both sides.","Record the resulting elements on a binary tree with disjoint comparable contributions.","Select even levels for joins; odd levels witness negative signs beyond divergence."],"Each finite signed pattern contains infinitely many whole prescribed pieces.","Subsequential completeness supplies the joins; the continuum-sized family is independent."),
1163:("Transporting few operators into bounded sequences","embed",["Evaluate each continuous function at every point of a countable dense sequence.","The supremum on that sequence equals the full norm: the image is closed.","Conjugate an operator through evaluation and use Schlackow’s multiplication plus remainder."],"On the closed image, multiplication becomes coordinatewise multiplication.","The remainder stays weakly compact. No projection from ℓ∞ is needed.")
}

def box(s,x,y,w,h,word,c):
 s.box((x,y,x+w,y+h),c,"#0a1622",12)
 n=23
 while s.d.textlength(word,font=font(n,"r"))>w-16:n-=1
 s.text(x+w/2,y+h/2,word,n,c)

def art(s,kind,k,t,i):
 a,b,c,d=COL[:4];u=ease(t/5)
 if kind=="phase":
  for row in range(2):
   shift=0 if row==0 else 17*u
   for j in range(7):
    x=156+68*j+shift;y=250+133*row
    s.box((x,y,x+59,y+86),a if j%2==0 else b,"#12233a",5)
   s.text(388,355+132*row,("shift qᵢ","shift qⱼ")[row],22)
  s.arrow((653,358),(756,358),GREY)
  s.d.ellipse((828,225,1089,486),outline=a,width=4);th=.12+1.5*(1-u)/(k+1)
  s.line((959,355),(959+130*math.cos(th),355-130*math.sin(th)),b,4)
  s.dot(959+130*math.cos(th),355-130*math.sin(th),10,b);s.text(959,533,"phase mod 1",24)
 elif kind=="graded":
  s.dot(323,353,20,a)
  for j,col in enumerate((a,b)):
   x=260+127*j;s.d.arc((x-118,206,x+118,383),0,320,fill=col,width=5)
   s.text(x,198,("f : degree 0","Uq : degree q")[j],25,col)
  s.arrow((469,359),(603,359),GREY)
  box(s,638,244,490,91,"Uq f = αq(f) Uq",a)
  box(s,638,390,490,91,("Unlabeled path" if k==0 else "Scalar phase at degree q"),b)
 elif kind=="stone":
  for j in range(2):
   x=188+675*j;box(s,x,218,253,73,("Baire Stone lift","Compact Stone lift")[j],COL[j])
   s.arrow((x+126,297),(x+126,396),GREY);box(s,x,402,253,68,("Original Baire source","Original compact target")[j],COL[j])
  s.box((505,247,778,470),c)
  for j in range(4):
   s.dot(568+149*(j%2),303+105*(j//2),13,a if j%2==0 else b)
  s.text(642,526,"Both values in every rectangle",26,c)
 elif kind in ("rows","dyadic","lists","signs"):
  N=8
  for row in range(3):
   for j in range(N):
    x=255+109*j;y=225+123*row
    if kind=="rows": v=("L","·","H")[(row+j//3)%3]; color=a if v=="L" else b if v=="H" else GREY
    elif kind=="dyadic": v=str(j//(4>>row));color=b if 3<=j<=4 and k>=1 else a
    elif kind=="lists": v="●" if (j+row)%4==0 else "○";color=b if j<2 and row==k else a
    else: v="+" if (row*5+j*j+j//3)%5<2 else "−";color=a if v=="+" else b
    box(s,x-29,y-31,58,62,v,color)
   s.text(151,y,("scale" if kind=="dyadic" else "row")+f" {row+1}",21,GREY)
  j=int(7*u)
  if kind=="rows":s.box((221+109*j,182,289+109*j,506),c)
  if kind=="dyadic":s.box((542,181,741,507),c)
  if kind=="lists":s.box((218,179+123*k,408,269+123*k),b)
  if kind=="signs":s.line((248,528),(248+770*u,528),c,5)
  s.text(641,559,{"rows":"Cuts and oscillation tests", "dyadic":"Adjacent cells only","lists":"Empirical counts on a finite test","signs":"Disjoint sign blocks; variance ≤ constant / n²"}[kind],24)
 elif kind=="branch":
  levels=[[(640,179)],[(447,285),(834,285)],[(319,402),(547,402),(734,402),(952,402)]]
  for h in range(1,3):
   for j,pt in enumerate(levels[h]):
    q=levels[h-1][j//2];s.line(q,pt,c if j%2==k%2 else GREY,4);s.dot(*pt,9,a if j%2==k%2 else b)
  s.text(396,500,"positive: chosen even level",24,a);s.text(893,500,"negative: odd level",24,b)
 elif kind=="embed":
  s.line((148,362),(509,362),a,4)
  for j in range(7):
   x=148+j*60;s.dot(x,362,9,a);s.text(x,402,f"x{j+1}",18,GREY)
  s.arrow((539,359),(671,359),GREY)
  for j in range(5):
   x=701+j*93;box(s,x,316,77,77,("f(x"+str(j+1)+")") if j<4 else "…",a if j<=4*u else GREY)
  s.text(645,509,"Norm preserved by evaluation on dense points",24,c)

def make(t,i):
 title,kind,steps,result,caveat=DATA[i]
 s=Scene("m"+str(i),"TOPOLOGY  /  VISUAL PROOF",t,D)
 if t<27:
  j=int(t/9);s.head(title);art(s,kind,j,t%9,i);s.cap(steps[j])
 else:
  s.head("Conclusion");s.box((115,258,1165,450),COL[0],"#102033")
  n=32
  while s.d.textlength(result,font=font(n,"s"))>1000:n-=1
  s.text(640,351,result,n,COL[0],"s");s.cap(caveat)
 return s.im

EPISODES.update({"m"+str(i):(lambda t,i=i:make(t,i),D) for i in DATA})
if __name__=="__main__":main()
