from render_proof_series import *

D=36
# Each entry follows the decisive steps in its corresponding written solution.
DATA={
"m295":("A SMALL UNBOUNDED GROUP","Keep the covers and preserve the bad product","prefix",
("Under CH, retain the assigned small-diameter covers at every stage of a countable group.",
 "Baire category supplies a generator respecting all old covers and exceeding the current bound infinitely often.",
 "Code the two bad factors by their binary prefixes. A long unique prefix isolates each integer coefficient."),
 "L × K(X) × K(Y) has strong measure zero", "The closed slice at 0 contains the non-Menger product.", "Under CH. The antecedent consistency result is due to T. Weiss."),
"m296":("SPARSE INTEGER SUPPORTS","Encode failure of Rothberger in disjoint tails","support",
("Use a distinct branch to code each sparse range Aα. Long prefixes make distinct ranges almost disjoint.",
 "A nonzero coefficient survives on the tail of its range, beyond the other finitely many ranges.",
 "Enumerate the support and read its coded values. Every candidate choice is missed by some coded sequence."),
 "Strong measure zero and Menger, but not Rothberger", "Take L × K; L supplies unboundedness. The model has ℵ₁ < 𝔡.", "Consistency result credited to T. Weiss."),
"m298":("BOREL GAMMA GROUP UNDER CH","Refine perfect pieces while testing integer words","fusion",
("Split each active perfect piece into small clopen descendants, preserving the requested cylinders.",
 "At a finite round, test all tuples with bounded coefficients and offsets from a finite part of the group.",
 "A Borel rectangle argument shrinks the pieces together so one selected cover member passes all tests."),
 "One group works in every finite power", "Every fixed word eventually uses active pieces and coefficients in range.", "The CH recursion schedules all cover sequences. Brendle’s construction is the antecedent."),
"m300":("LINEAR REFINEMENT NUMBER","Choose almost-nested sets without losing centeredness","cohen",
("At a countable stage, intersect the new Aα with successively more of the earlier chosen sets.",
 "A fresh Cohen coordinate picks one element from each decreasing finite intersection.",
 "For each finite test, dense conditions force arbitrarily large hits. The choices preserve centeredness."),
 "p = p* is relatively independent", "CH gives equality. The Cohen model gives p = ℵ₁ < p*.", "Consistency results: Machura, Shelah and Tsaban."),
"m308":("MEAGER-ADDITIVITY OF PRODUCTS","Allocate existing slots in nested groups","slots",
("Cover Y in finite consecutive groups Iⱼ. Label each group by the smallest diameter allowance in it.",
 "Use those minima as the requests for covering X. Group these new slots into finite groups Jₖ.",
 "In slot i of Iⱼ use Uⱼ × Vᵢ. Merge the groups using Jₖ. Every pair is captured in every late group."),
 "Meager-additivity survives products", "One rectangle occupies each original slot, with no extra diameter cost.", "The grouped-cover criterion is credited to Zindulka."),
"m309":("NULL-ADDITIVITY OF PRODUCTS","Fit a k by k cover into row n","grid",
("Use the bounded-row criterion: row k covers each factor eventually with at most k small pieces.",
 "Form every rectangle of the two factor rows, so the combined row has at most k² pieces.",
 "Reuse that row for k² ≤ n < (k+1)². Request the diameter of the strictest row in advance."),
 "Null-additivity survives products", "Both factor memberships hold eventually for each pair.", "Bounded rows imply null-additivity by the summable-cube argument. Prior answer: T. Weiss."),
"m310":("MEAGER-ADDITIVITY AND BINARY CODES","Pull one short interval back to three cylinders","dyadic",
("Each prefix of length m maps onto a closed interval in a dyadic grid of mesh h.",
 "An interval of length at most h can meet at most three closed cells, including endpoint contacts.",
 "Replace slot j by three consecutive slots. Request a diameter small enough for the tightest of the three."),
 "The full binary preimage is meager-additive", "Tripling the slots preserves eventual capture by finite groups.", "Both binary expansions of a dyadic are covered. Prior answer: T. Weiss."),
"m311":("NULL-ADDITIVITY AND BINARY CODES","Triple the row budget, not the diameter","dyadic",
("At a dyadic scale each small real piece pulls back into at most three cylinders.",
 "The bounded-row cover of the real set has at most k pieces in row k.",
 "Use at most 3k pieces for rows 3k through 3k+2, with the smallest requested diameter in that block."),
 "The full binary preimage is null-additive", "The new row has at most n pieces when 3k ≤ n, and capture is eventual.", "Cantor-space bounded rows give null-additivity by Shelah’s criterion."),
"m349":("THE COMPACT-OPEN SPACE","Move a large oscillation away from every compact","cylinder",
("On the cylinder of n initial zeros, require all pairs of function values to differ by at most 1.",
 "These tests give an increasing closed cover. Modify f on exactly one clopen subcylinder Vᵢ.",
 "The modified function fails the test. Every compact set sees only finitely many coordinate values i."),
 "The compact-open space of the irrationals is M₁", "The modified functions converge back to f on every compact set.", "The closed-cover criterion supplies M₁. This specializes Tamano’s solution."),
"m370":("CONTINUOUS WEAK SELECTIONS","Force any proposed linear order to alternate","alternate",
("Give each proposed linear order on the binary tree a separate branch.",
 "On that branch choose paired sequences with all cross-arrows oriented the same way.",
 "In the proposed order, force their pairwise comparisons to alternate. Add a limit to each tail."),
 "Weak selection does not imply weak orderability", "Uniform tail orientations give continuity; two distinct ordered limits forbid alternation.", "The construction adapts Hrušák and Martínez-Ruiz.")
}
def card(s,x,y,w,h,msg,col):
 s.box((x,y,x+w,y+h),col,"#0a1623");s.text(x+w/2,y+h/2,msg,22,col)
def rail(s,y,arr,col,tick=False):
 for j,v in enumerate(arr):
  x=340+78*j
  s.dot(x,y,11,col if v else GRID)
  if tick:s.text(x,y+32,str(j+1),18,GREY)
def draw(s,name,k,dt,p):
 a,b,c,d=COL[:4]; n=min(10,3+int(dt*1.7))
 if name in ("prefix","support","fusion","cohen"):
  if name=="prefix":
   coords=[(410,214),(314,309),(518,309),(248,418),(373,418),(469,418),(572,418)]
   for j,(h,i) in enumerate(((0,1),(0,2),(1,3),(1,4),(2,5),(2,6))):
    s.line(coords[h],coords[i],a if i in (1,4) else GREY,4)
   for j,pt in enumerate(coords):s.dot(*pt,10,a if j in (0,1,4) else GREY)
   s.arrow((612,334),(738,334),GREY)
   card(s,755,276,345,115,"prefix coordinate = 1",a)
   s.text(630,546,"Distinct branches separate at some finite depth.",25)
  elif name=="fusion":
   for j in range(5):
    xx=202+j*177
    for h in range(2):
     card(s,xx,227+h*130,143,72,("Piece","Refine")[h]+f" {j+1}",COL[j])
     if h:s.arrow((xx+72,305),(xx+72,347),GREY)
   s.text(640,539,"Choose one cover member for all finite expressions on the product.",23)
  else:
   for i in range(3):
    y=230+i*122
    pat=([1 if (j+i)%3==0 else 0 for j in range(10)] if name=="support" else [j>=i and (i<2 or j%3!=0) for j in range(10)])
    s.text(206,y,("Range" if name=="support" else "Intersection")+f" {i+1}",22)
    rail(s,y,pat,COL[i],i==2)
    if k>=1 and name=="cohen":
     idx=(i*3+2)%10
     if pat[idx]:s.box((315+78*idx,y-27,365+78*idx,y+27),d)
   s.text(640,547,"A surviving tail keeps its coefficient." if name=="support" else "Fresh coordinate picks an element that satisfies all finite constraints so far.",23)
 elif name=="slots":
  for j in range(4):
   l=167+j*246
   card(s,l,226,213,64,f"U{j+1} for group I{j+1}",COL[j])
   for i in range(3):
    x=l+45+62*i
    if j*2+i<=n:
     s.arrow((l+108,299),(x,363),GREY,2);s.dot(x,381,13,COL[j])
   s.text(l+106,439,f"Y slots in I{j+1}",20)
  if k>=2:
   s.box((147,204,638,472),d);s.box((639,204,1137,472),d)
   s.text(640,548,"Each merged group contains the needed slots.",23)
 elif name=="grid":
  for j in range(4):
   s.text(390+105*j,206,f"U{j+1}",22,a)
   s.text(244,266+68*j,f"V{j+1}",22,b)
   for i in range(4):
    x=390+105*i;y=266+68*j
    s.box((x-32,y-23,x+32,y+23),c if i<=n and j<=n else GRID,"#131839",6)
  s.text(978,302,"4 × 4 = 16",29,c)
  s.text(978,383,"Use in rows 16–24",24,d)
 elif name=="dyadic":
  s.line((194,330),(1084,330),GREY)
  for j in range(6):
   x=190+j*179
   s.line((x,299),(x,365),GREY,2)
   if j<5:s.text(x+90,292,("000","001","010","011","100")[j],22,a)
  for j in (1,2,3):s.box((190+j*179+1,342,190+(j+1)*179-1,425),b)
  s.line((548,331),(727,331),a,7)
  s.dot(548,331,7,a);s.dot(727,331,7,a)
  s.text(640,211,"The segment meets its own cell and both neighbors at the endpoints.",22)
  if k>=1:s.text(640,531,"The three highlighted prefix cylinders have diameter at most h.",24,b)
 elif name=="cylinder":
  for j in range(6):
   x=182+j*157; y=378 if k==0 or j!=min(5,int(dt/2)) else 251
   card(s,x,428,125,58,f"V{j}",c)
   s.dot(x+63,y,13,b if y<378 else a)
  s.line((175,382),(1090,382),GRID,2)
  s.text(640,199,"One clopen piece is modified; finitely many values are visible on a compact.",23)
 elif name=="alternate":
  for j in range(6):
   x=269+144*j;ya,yb=((278,421) if j%2==0 else (421,278))
   s.dot(x,ya,12,a);s.dot(x,yb,12,b);s.text(x,ya-27,f"a{j}",19,a);s.text(x,yb-27,f"b{j}",19,b)
   if j<=n:s.arrow((x+10,ya),(x+10,yb),GREY,2)
  s.text(640,509,"Order position alternates, but the selection always chooses a.",24)

def episode(t,p):
 series,head,kind,steps,end,claim,credit=DATA[p]
 s=Scene(p,series,t,D)
 if t<27:
  k=int(t/9);s.head(head);draw(s,kind,k,t-9*k,p);s.cap(steps[k])
 else:
  s.head("Conclusion");s.box((105,228,1175,478),COL[0],"#0a1623")
  n=35
  while s.d.textlength(end,font=font(n,"s"))>1010:n-=1
  s.text(640,349,end,n,COL[0],"s")
  s.cap(claim,credit)
 return s.im

EPISODES.update({p:(lambda t,p=p:episode(t,p),D) for p in DATA})
if __name__=="__main__":main()
