from render_proof_series import *
D=32
DATA={
773:("Two hyperspace orbits","Build the full proximity list at each mesh.","Recover a marked homeomorphism from controlled matches at arbitrarily fine meshes.","Two incompatible codes exist; every triple contains a compatible pair."),
774:("Exactly m hyperspace orbits","Approximate the hyperspace with finite distance tables.","A match recovers a homeomorphism of the whole hyperspace, not necessarily of X.","Find m pairwise incompatible codes. Among any m+1, two must match."),
802:("A strong deformation onto ample continua","Measure the smallest Whitney increase needed to reach an ample superset.","Take the union of all extensions within the current Whitney allowance.","At full allowance the union is ample. For ample inputs the allowance is zero."),
1042:("A finite-word obstruction in S∞","Use commuting left and right translations on BS(2,3).","The diagonal tests spread the defining relation from one point to its left orbit.","A compact closure makes that orbit finite, where w must vanish. But the test moves x."),
1057:("A Penrose bundle outside Kronecker classes","The Penrose hull has five integral cohomology directions; eigenfunctions span at most four.","Add a class outside their span to one coordinate of a large linear torus factor.","The large linear term maintains leafwise invertibility, but the new class excludes homotopy."),
1058:("Pure point spectrum does not force a Kronecker bundle","The Penrose action has pure point spectrum and a rank-four eigenvalue group.","Perturb one torus coordinate by a class outside the eigenfunction subgroup.","The fibers remain totally disconnected; the class cannot come from a Kronecker factor."),
1059:("Phase drift destroys proximality","Growing unmarked windows give identical patches at the same time.","Lengthening each marked tile shifts the nth window by exactly Mₙ.","Vanishing would require a−b integral and α(a−b)+1/2 integral, impossible."),
1060:("Changing Sturmian tile lengths","A finite prefix count confines the real intercept to a shrinking intersection.","The shift displaces that intercept by alpha minus the current bit.","A continuous height correction removes variable roof lengths. Only mean time scaling remains."),
1061:("Two-sided finite distance tests","Sample each translation orbit at rational positions.","At every finite trial use the same two-sided continuity bounds and density requirements.","Compactness gives one matrix and one image point. Extend both ways on the dense orbits."),
1063:("Sturmian tilings are not weakly mixing","Recover the real intercept from closed prefix-count inequalities.","The intercept change makes the roof cohomologous to a positive constant c.","Height modulo c yields a nonconstant continuous circle eigenfunction, excluding weak mixing.")
}
def card(s,x,y,w,h,tx,c):
 s.box((x,y,x+w,y+h),c,"#101d2d")
 s.text(x+w/2,y+h/2,tx,22,c)
def fig(s,p,j,t):
 a,b,c,d=COL[:4]; y=350; u=min(1,t/4)
 if p in (773,774):
  n=3 if p==773 else 5
  for k in range(n):
   x=250+k*780/(n-1)
   for z in range(3+k%2):s.dot(x+26*z-30,230+z%2*35,10,COL[k])
   card(s,x-62,320,124,56,("Code " if p==773 else "Rep ")+str(k+1),COL[k])
  if j<2:
   for k in range(n-1):
    x=250+k*780/(n-1);s.arrow((x+75,348),(x+780/(n-1)-77,348),GREY,2)
   s.text(640,485,"Hausdorff distance tables at successively finer meshes",26)
  else:
   s.text(640,477,"2 incompatible; a compatible pair among every 3" if p==773 else "m incompatible; a compatible pair among every m+1",26,d)
   s.text(640,529,"Infinitary criterion for each hyperspace separately",21,GREY)
 elif p==802:
  for k in range(j+1):
   r=82+int((k+0.5*u)*58)
   s.d.ellipse((640-r,354-r,640+r,354+r),outline=COL[k],width=5)
  s.dot(640,354,17,a);s.text(640,315,"B",24,a)
  s.text(640,584,("Whitney level μ(B)","Union at allowance t · c(B)","Contains an ample minimizing extension")[j],24)
 elif p==1042:
  for k in range(7):
   x=230+135*k
   s.dot(x,y,18,a if k==0 else b)
   if k<6:s.arrow((x+22,y),(x+110,y),c)
  if j>=1:s.box((180,276,1095,424),a)
  s.text(640,247,("x = identity; left and right word actions","The relator fixes the entire left orbit","Finite orbit: w fixes x, contradicting the test")[j],25)
  s.text(640,480,("t a² t⁻¹ = a³","Diagonal translations transfer the relation","w = [t a t⁻¹, a]")[j],27)
 elif p in (1057,1058):
  for k in range(5):
   x=230+k*205
   s.arrow((x,414),(x,254),a if k<4 else b,5)
   s.text(x,447,("e"+str(k+1)) if k<4 else "b",25,a if k<4 else b)
  if j>=1:
   s.box((167,213,907,493),a)
   s.text(640,548,"large linear factor  +  non-eigenfunction displacement",23,c)
  if j==2:s.text(640,185,"Outside the eigenfunction homotopy classes",27,b)
 elif p==1059:
  for r in range(2):
   x=183
   for k in range(14):
    mk=r==1 and k in (1,2,4,5)
    w=59+(31 if mk and j>=1 else 0)
    s.box((x,244+100*r,x+w-3,303+100*r),b if mk else a,"#161b29",5)
    x+=w
  s.text(640,505,("Same length; growing identical windows","Marked tiles add Mₙ units","(a−b+Mₙ, α(a−b+Mₙ)) mod 1")[j],25)
 elif p in (1060,1063):
  if j==0:
   for k in range(5):
    x=225+68*k
    s.line((x,235+57*k),(1075-68*k,235+57*k),COL[k],5)
   s.text(640,544,"Pₙ ≤ τ + nα ≤ Pₙ + 1",27)
  elif j==1:
   for k in range(6):
    x=183+150*k
    card(s,x,254-(k%2)*45,125,88,("r(x)","c")[k%2],COL[k%2])
   s.text(640,488,"r(x) = c + u(σx) − u(x)",30)
  else:
   r=147;cx=640;cy=351;ang=2*math.pi*u
   s.d.ellipse((cx-r,cy-r,cx+r,cy+r),outline=a,width=5)
   s.dot(cx+r*math.cos(ang),cy-r*math.sin(ang),14,b)
   s.text(cx,cy,"exp(2πis/c)" if p==1063 else "constant roof c",26,d)
 elif p==1061:
  for k in range(7):
   x=225+137*k
   s.dot(x,253+(k%2)*30,11,a)
   s.dot(x,429-(k%3)*25,11,b)
   if k<=2+int(u*4):s.line((x,281),(x,398),GREY,2)
  s.text(640,532,("Rational translates sample both hulls","Control distances in both directions","Finite nets prevent recovery of a mere subhull")[j],25)

def scene(t,p):
 title,*lines=DATA[p]
 s=Scene("m"+str(p),"VISUAL PROOF",t,D)
 s.head(title)
 j=min(2,int(t/10))
 fig(s,p,j,t-10*j)
 s.cap(lines[j])
 return s.im
EPISODES.update({f"m{p}":(lambda t,p=p:scene(t,p),D) for p in DATA})
if __name__=="__main__":main()
