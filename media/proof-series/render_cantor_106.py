from render_proof_series import *

D=36
A,B,C,E,F=COL

def txt(s,x,y,v,n=25,c=WHITE,maxw=1110):
    while s.d.textlength(v,font=font(n,"r"))>maxw:n-=1
    s.text(x,y,v,n,c)

def card(s,x,y,w,h,v,c):
    s.box((x,y,x+w,y+h),c,"#0b1422",14)
    txt(s,x+w/2,y+h/2,v,26,c,w-14)

def rail(s,x,y,words,t):
    for j,(v,c) in enumerate(words):
        if t<j*.23:continue
        card(s,x+136*j,y,111,57,v,c)

def stages(s,data,k):
    head,text,foot=data[k]
    txt(s,640,75,head,44)
    txt(s,640,640,text,22)
    txt(s,640,673,foot,17,GREY)

def branch(s,x,y,c,d=130):
    s.dot(x,y,16,c)
    for j in range(1,8):
        xx=x+(-1)**j*d/(j+1); yy=y+22+14*j
        s.dot(xx,yy,6,c)
    s.text(x,y-35,"p",23,c)

def explainer(t,p):
    s=Scene(p,"FINITE TESTS AND COMPACTA",t,D);k=min(3,int(t/9));u=t%9
    if p=="m1168":
        data=[
            ("Record a trace on each branch","Use differences f(p) − f(∞) on the scattered compactification.","Each function has countably many nonzero traces."),
            ("Test a surviving branch","Outside countably many branches, dₐT = c(T)dₐ.","Test T on the clopen branch indicator to read its scalar."),
            ("One fixed range from countably many traces","Remove finite overlaps to get disjoint tails on the exceptional branches.","Subtract the constant at infinity and the tail functions."),
            ("The residual range sits in a copy of c₀","The remaining values on isolated points vanish at infinity.","Koszmider–Laustsen supply the scalar-plus-separable input.")]
        stages(s,data,k)
        if k<2:
            for j,(x,c) in enumerate(zip([230,420,610,800,990],COL)):
                branch(s,x,266,c if k==0 or j==2 else GREY)
                if k==1:
                    txt(s,x,480,"uₐ → Tuₐ" if j==2 else "·",22,c)
            s.dot(637,183,13,WHITE);s.text(669,183,"∞",24)
        else:
            rail(s,315,236,[("t₁",A),("t₂",B),("t₃",C),("···",E),("0",GREY)],u)
            rail(s,315,388,[("r₁",A),("r₂",B),("r₃",C),("→ 0",E)],u)
            txt(s,239,264,"traces",23);txt(s,239,415,"isolated",23)
            if k==3: txt(s,640,535,"constant  ⊕  c₀(traces)  ⊕  c₀(isolated points)",28,A)
    elif p in ("m1198","m1199"):
        weak=p=="m1199"
        data=[
            ("Test scalar tables on finitely many vectors","The definition is internal: it uses only continuous linear forms and finite tests.","For weak linear spaces these evaluations give the weak-star topology." if weak else "Pointwise bounded closed families of forms are weak-star compact."),
            ("A compact copy gives the lower bound","The map x ↦ δₓ sends X into the test space by evaluation.","It is an embedding because continuous functions separate points."),
            ("Every linear form belongs to a compact layer","Continuity forces each functional on Cₚ(X) to depend on finitely many coordinates.","The n-th layer uses at most n evaluations and coefficients bounded by n."),
            ("An oversized free sequence cannot hide in layers","A long free sequence in a compact family would still be long in one compact layer.","The countability of the layers forces that contradiction. Classical compact tightness inputs credited.")]
        stages(s,data,k)
        if k==0:
            for j in range(4):
                txt(s,352+167*j,219,f"v{j+1}",26,COL[j])
                for i in range(3):card(s,308+167*j,261+88*i,88,57,str((j+2*i)%5),COL[j] if j<1+int(u/2) else GREY)
            txt(s,201,382,"tables",25)
        elif k==1:
            for j in range(4):
                x=304+201*j
                s.dot(x,261,13,COL[j]);s.arrow((x,290),(x,405),GREY)
                card(s,x-53,416,106,62,f"δ{x and j+1}",COL[j])
            txt(s,640,551,"t(X) ≤ φ(Cₚ(X))",34,A)
        else:
            for j in range(3):
                x=244+255*j
                s.box((x,252,x+210,482),COL[j],"#0b1422")
                txt(s,x+105,288,f"Layer {j+1}",22,COL[j])
                for i in range(6):
                    if k==3 and j<2 and i>1:continue
                    s.dot(x+33+48*(i%4),356+45*(i//4),9,COL[j])
            txt(s,640,549,"Each layer has tightness at most t(X).",27,A)
    else:
        data=[
            ("A mean on a scattered compact space?","Start with a countable dense discrete part and an ordinal remainder.","Assume a separately continuous commutative idempotent mean."),
            ("Synchronize on a closed unbounded set","Countably many bounded exceptional sets can be cut off together.","On a club C, each captured discrete d satisfies m(c,d)=c for c in C."),
            ("Capture many successor points","Separate m(c,a) from a at an active successor a.","The resulting disjoint neighborhoods force nearby discrete points into the captured set."),
            ("Commutativity forces a collision","Pick distinct x,y in both the club and the closure of the captured set.","Separate continuity gives x=m(x,y)=m(y,x)=y. Banakh–Bonnet–Kubiś credited.")]
        stages(s,data,k)
        P=(237,434,628,824,1020)
        for j,x in enumerate(P):
            s.dot(x,252,13,A if k>=1 else GREY)
            txt(s,x,216,("α₀","c","a","x","y")[j],24,A)
        s.line((180,276),(1094,276),GRID,3)
        if k<3:
            for i in range(25):
                x=213+35*i;y=434+22*((i*3)%5-2)
                s.dot(x,y,7,B if k==2 and 8<=i<=15 else GREY)
            txt(s,640,536,"dense discrete points d",23)
        if k==2:
            s.box((450,368,773,504),B);s.arrow((616,368),(628,272),B)
        if k==3:
            card(s,321,390,266,90,"m(x,y) = x",B);card(s,692,390,266,90,"m(y,x) = y",C);s.arrow((597,435),(678,435),WHITE)
    return s.im

SPECS={
"m1452":("Can rigid Cantor sets have different dimensions?","Choose a rigid wild Cantor set and realize dimension 1.","Match a tame subcarrier to a Cantor dust of dimension 3.","Same ambient class, dimensions 1 and 3.","Garity–Repovš–Wright supply the rigid example; ambient conjugacy preserves rigidity."),
"m1453":("Can dimension detect rigidity?","Start with a rigid wild set and a nonrigid wild set.","Use controlled matching to prescribe the same dimension s in each class.","Below 1 excludes rigidity; every s in [1,3] is ambiguous.","Väisälä’s lower-end realization and controlled matching are used in R³."),
"m1454":("What is the minimum rigid dimension?","Tame Cantor embeddings admit a nontrivial ambient symmetry.","Rigid implies wild; wild sets in R³ have dimension at least 1.","The minimum is 1 and is attained.","Realize the demension of a rigid wild example, using Väisälä’s theorem."),
"m1455":("Can different genera share a dimension?","Start with wild Cantor sets of global genus 1 and 2.","Realize dimension 1 separately in their ambient classes.","Genus 1 and genus 2, both of dimension 1.","Transporting defining sequences preserves their distinct genera."),
"m1456":("Which dimensions occur at each genus?","A positive-genus Cantor set is wild; genus zero is tame.","Match small source cubes to a tame dust of prescribed Hausdorff dimension.","At genus zero: [0,3]. At every realized positive genus: [1,3].","Even within a fixed ambient class. Global Hausdorff dimension in R³.")
}

def cubes(s,x,y,z,r,c,depth):
    s.box((x,y,x+z,y+z),c,None,2)
    if depth:
        q=z*r; pad=z*.045
        for yy in (y+pad,y+z-pad-q):
            for xx in (x+pad,x+z-pad-q):cubes(s,xx,yy,q,r,c,depth-1)
def spectrum(s,y,lo,c,name,u):
    x=350;w=620
    s.line((x,y),(x+w,y),GRID,8)
    till=min(3,lo+u*.85)
    s.line((x+w*lo/3,y),(max(x+w*lo/3+1,x+w*till/3),y),c,8)
    for j in range(4):
        s.dot(x+w*j/3,y,7,c if j>=lo else GREY);txt(s,x+w*j/3,y+30,str(j),17,GREY)
    txt(s,211,y,name,22,c,195)
def geometric(t,p):
    s=Scene(p,"GEOMETRIC TOPOLOGY OF CANTOR SETS",t,D);k=min(3,int(t/9));u=t%9
    if p=="m1451":
        data=[
            ("Can total volume distinguish wild Cantor complements?","Assume a complete finite-volume hyperbolic metric.","The classical thick–thin theorem yields a compact core and finitely many cusps."),
            ("Cut the Cantor set into more ports than cusps","Separate k+1 nonempty clopen Cantor pieces by disjoint open neighborhoods.","The complement of those neighborhoods is compact and avoids the Cantor set."),
            ("A connected cusp cannot cross two separated ports","Enlarge the compact core to contain the compact separator.","Every port still meets the complement of the new core."),
            ("Every complete hyperbolic metric has infinite volume","There cannot be k cusps accounting for k+1 disjoint ports.","The result does not address convex-core, renormalized, or incomplete volumes.")]
        stages(s,data,k)
        if k==0:
            s.box((365,258,915,465),A,"#0d1723")
            txt(s,640,357,"compact core",35,A)
            for j,x in enumerate([403,641,878]):
                s.arrow((x,257),(x,186),COL[j]);txt(s,x,157,f"cusp {j+1}",20,COL[j])
        elif k<3:
            for j,x in enumerate([248,510,773,1030]):
                s.box((x-93,257,x+93,455),COL[j],"#0d1723")
                for n in range(7):
                    s.dot(x-63+21*n,348+((n*7)%36)-18,5,WHITE)
                txt(s,x,495,f"port {j+1}",21,COL[j])
                if k==2 and j<3:s.arrow((x,242),(x,198),COL[j])
            if k==2:txt(s,1030,212,"unassigned",22,F)
        else:
            txt(s,640,352,"k cusps < k+1 ports",46,A)
        return s.im
    title,step1,step2,conclusion,credit=SPECS[p]
    txt(s,640,75,title,42)
    if k==0:
        txt(s,640,640,step1,22)
        if p=="m1454":
            for i,x in enumerate([262,418,570,712,864,1019]):s.dot(x,330,11,COL[i%5])
            s.arrow((327,407),(935,407),GREY);txt(s,640,485,"Tame model: reflect the Cantor set.",27)
        else:
            d=min(2,int(u/1.4))
            cubes(s,216,215,285,.21,A,d);cubes(s,781,215,285,.28,B,d)
            txt(s,359,542,"original ambient class" if p!="m1455" else "genus 1",22,A)
            txt(s,924,542,"target dust (schematic)" if p not in ("m1455","m1453") else ("genus 2" if p=="m1455" else "nonrigid wild class"),22,B)
    elif k==1:
        txt(s,640,640,step2,21)
        if p in ("m1452","m1453","m1456"):
            d=min(2,int(u/1.5))
            cubes(s,183,201,300,.21,A,d);cubes(s,796,201,300,.35,B,d)
            s.arrow((505,350),(774,350),E)
            txt(s,640,306,"match each pair",24,E)
            txt(s,640,555,"At each stage, move the little cubes inside their parent.",25)
        else:
            spectrum(s,368,1,A,"Wild class",u)
            txt(s,640,485,"Realize the lower endpoint by an ambient homeomorphism.",24)
    elif k==2:
        if p in ("m1452","m1453","m1456"):
            cubes(s,244,231,280,.21,A,2);cubes(s,752,231,280,.35,B,2)
            s.arrow((550,371),(725,371),E)
            txt(s,640,550,"Uniformly shrinking meshes give an ambient homeomorphism.",25)
            txt(s,640,640,"Off the matched subcarrier the maps stabilize locally and are Lipschitz there.",21)
            txt(s,640,673,"Only the selected subcarrier contributes a larger Hausdorff dimension.",17,GREY)
        else:
            txt(s,640,333,"dimension 1",49,E)
            txt(s,640,465,"The ambient move preserves the defining topological property.",26)
            txt(s,640,640,conclusion,22)
    else:
        if p=="m1453":
            spectrum(s,281,1,A,"rigid",u);spectrum(s,433,1,B,"nonrigid wild",u)
        elif p=="m1456":
            spectrum(s,281,0,A,"genus zero",u);spectrum(s,433,1,B,"positive genus",u)
        elif p=="m1452":
            for x,v,c in [(392,"1",A),(888,"3",B)]:
                s.dot(x,339,37,c);txt(s,x,339,v,32,BG);txt(s,x,452,"rigid",26,c)
            s.arrow((466,339),(811,339),E);txt(s,640,287,"ambient homeomorphism",23)
        elif p=="m1455":
            card(s,229,273,305,110,"genus 1",A);card(s,746,273,305,110,"genus 2",B)
            txt(s,640,486,"Hausdorff dimension 1 for both",31,E)
        else:
            txt(s,640,354,"minimum = 1",55,E)
        txt(s,640,640,conclusion,23)
        txt(s,640,673,credit,17,GREY)
    return s.im
for p in ("m1168","m1198","m1199","m1407"):
    EPISODES[p]=(lambda t,p=p:explainer(t,p),D)
for p in ("m1451",*SPECS):
    EPISODES[p]=(lambda t,p=p:geometric(t,p),D)
if __name__=="__main__":main()
