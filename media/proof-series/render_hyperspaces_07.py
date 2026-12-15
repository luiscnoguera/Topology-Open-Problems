from render_proof_series import Scene,COL,GREY,GRID,EPISODES,main,ease
import math,itertools
D={
420:("Are separable Fréchet groups metrizable?",("Choose finite blocks","Pass to a countable Boolean group","Two consistent outcomes"),("Under CH the construction schedules convergence requirements along ω₁.","The finite-block reservoirs give the Fréchet property without a countable local base.","The countable example is separable; Hrušák–Ramos-García give the opposite model.")),
605:("Unicoherence of symmetric products",("Resolve the continuum by finite trees","Separate finite sets at a late stage","Recover a connected intersection"),("Cook’s theorem supplies the finite tree stages; their symmetric products contract.","Distinct points separate simultaneously after projecting to a sufficiently late tree.","Projected intersections are connected. Their inverse limit is the original intersection.")),
606:("A planar neighborhood at the top",("Take nearby Whitney levels","Lift a triod using sliding unions","The level is an arc or circle"),("An upper Whitney band lies in the planar neighborhood of the maximal continuum.","Sliding unions lift the three arms to nearby levels, producing disjoint planar triods.","Moore’s theorem excludes that family. The Whitney-level criterion gives a 2-cell.")),
610:("Can a symmetric product detect a dendrite?",("Recognize dimension and local connectedness","Test for an embedded circle","A circle retract would contradict contraction"),("Separated carriers give product charts; Vietoris neighborhoods recover local connectedness.","A circle in the resulting one-dimensional continuum would be a retract.","Its finite symmetric product is noncontractible, unlike the dendrite’s. No circle remains.")),
613:("Recognizing compactifications of the ray",("Order distinct points on the ray","A triod obstructs the local chart","Recover a one-ended ray"),("The dense ray gives charts by sorting each finite set of distinct points.","The corresponding open part of Y cannot contain a triod: the local product would not embed.","Boundary data rule out a line, leaving a ray whose closure is Y.")),
614:("A finite graph with no embedding into R⁴",("Join disjoint copies of K₅","Choose one point in each carrier","The product cannot embed in R⁴"),("Use a single bridge to join the copies into one finite connected graph X.","The unordered set {x,y} identifies each point by its disjoint carrier: the chart is injective.","Skopenkov’s theorem forbids K₅ × K₅ in R⁴, hence forbids the larger F₂(X).")),
618:("Avoiding closed zero-dimensional obstacles",("Thicken obstacles in the product","Cross without touching a thickening","Descend through the finite-fiber quotient"),("Disjoint small closed thickenings cover the zero-dimensional set in Xⁿ.","Boundary bumping and the crossing lemma yield a continuum neighborhood avoiding it.","Images of the finitely many lifted neighborhoods meet at B and contain a neighborhood of B.")),
622:("Recovering the triod from K(T)",("Mark points on a triod","Adjoin the shortest connecting arc","Recover the marked point"),("Cₚ consists of all subcontinua containing p; it includes the singleton {p}.","Adding the p–q arc moves each continuum at most d(p,q), and the reverse also holds.","The singleton lower bound is sharp. K(T) determines T, so no different X works.")),
623:("Recovering any finite graph from K(G)",("Mark points on a graph with a cycle","Adjoin a shortest arc","Recover the entire graph"),("Cₚ consists of all subcontinua containing p; this carrier may lie on a cycle.","Adding a shortest p–q arc gives the same upper bound even when paths are not unique.","Singletons give the inverse Lipschitz bound; compactness recovers X from K(X).")),
624:("Many ray compactifications with fixed remainder",("Trace successively finer tours","Insert extra visits between A and B","Beat every proposed countable list"),("The limit remainder is P: tours approach nets of finer and finer mesh.","Oscillations avoid C. A homeomorphism preserves ordered visits along the intrinsic ray.","A–C alternations bound the source window; exceed its A–B budget to defeat each candidate."))
}
def polygon(s,x,y,r,n=5,complete=False,color=None):
    a=[(x+r*math.cos(k*2*math.pi/n-math.pi/2),y+r*math.sin(k*2*math.pi/n-math.pi/2)) for k in range(n)]
    e=list(itertools.combinations(a,2)) if complete else list(zip(a,a[1:]+a[:1]))
    for p,q in e:s.line(p,q,color or GREY,4)
    for p,q in a:s.dot(p,q,8,color or COL[0])
    return a
def tree(s,x,y,r,tri=True):
    a=(x,y); b=[(x-r,y+r*.55),(x+r,y+r*.55),(x,y-r)]
    for p in b[:3 if tri else 2]:s.line(a,p,COL[0],6);s.dot(*p,8,COL[0])
    s.dot(*a,9,COL[3]);return b
def scene(t,k):
    title,heads,caps=D[k];j=min(2,int(t/8));u=ease((t%8)/5)
    s=Scene('m'+str(k),title.upper(),t,24);s.head(heads[j])
    if k==420:
        if j<2:
            for i in range(6):
                x=180+i*175
                s.box((x-58,249,x+58,460),COL[i%5])
                for h in range(6):
                    s.dot(x-24+48*(h%2),285+60*(h//2),10,COL[i%5] if (h+i)%4<int(u*4)+1 else GRID)
                s.text(x,497,'B'+str(i),23,GREY)
            s.text(640,191,'Finite supports in successive blocks' if j==0 else 'Countably many group elements; uncountably many CH stages',22)
        else:
            for i,(x,a,b) in enumerate([(341,'CH','Counterexample'),(939,'Hrušák–Ramos-García','All such groups metrizable')]):
                s.box((x-240,220,x+240,486),COL[i], '#111923')
                s.text(x,299,a,31,COL[i]);s.text(x,398,b,27)
    elif k==605:
        if j<2:
            for i in range(3):
                x=275+365*i;tree(s,x,345,100-12*i)
                s.dot(x-50*u,345+27*u,12,COL[1]);s.dot(x+45*u,345+25*u,12,COL[2])
                s.text(x,520,'Tree stage '+str(3-i),23)
                if i<2:s.arrow((x+118,345),(x+246,345),GREY)
        else:
            for i,x in enumerate([245,640,1035]):
                s.line((x-88,350),(x+68,350),COL[3],8)
                s.line((x-115,310),(x+40,310),COL[0],5)
                s.line((x-8,390),(x+111,390),COL[1],5)
                s.text(x,465,'connected overlap',22)
    elif k==606:
        for h in range(3):
            y=225+135*h;s.line((164,y),(1115,y),GRID,2);s.text(1150,y,'μ'+str(h),22,GREY)
            if h<=j:
                tree(s,455+h*170,y,53)
                if j==1:
                    xx=370+380*u;s.box((xx-75,y-50,xx+75,y+46),COL[1])
        if j==2:
            s.box((908,205,1099,396),COL[3],'#101c18');s.text(1003,300,'2-cell',36,COL[3])
    elif k==610:
        tree(s,298,337,144);s.text(298,530,'Dendrite X',25)
        s.arrow((492,338),(730,338),COL[2]);s.text(613,278,'Fₙ(X) ≅ Fₙ(Y)',24)
        if j:
            polygon(s,963,326,122,36,color=COL[1]);s.dot(963+122*math.cos(5*u),326+122*math.sin(5*u),11,COL[2])
            s.text(963,525,'Hypothetical circle in Y',25,COL[1])
        else:
            for i in range(3):s.box((808+i*110,291,888+i*110,382),COL[i]);s.dot(850+i*110,335,9,COL[i])
    elif k==613:
        s.line((230,390),(1070,390),COL[0],7);s.dot(230,390,13,COL[0]);s.text(230,461,'endpoint',24)
        for i in range(4):s.dot(320+(i+1)*(96+15*u),390,13,COL[i])
        if j==1:
            s.line((660,390),(660,237),COL[1],7);s.text(660,188,'forbidden third arm',28,COL[1])
        if j==2:s.arrow((1068,390),(1170,390),COL[0]);s.text(837,476,'dense ray',28,COL[3])
    elif k==614:
        a=polygon(s,300,343,145,5,True,COL[0]);b=polygon(s,980,343,145,5,True,COL[1]);s.line(max(a),min(b),GREY,4)
        if j>=1:
            for ps in [a,b]:
                p,q=ps[:2];s.dot(p[0]+(q[0]-p[0])*u,p[1]+(q[1]-p[1])*u,14,COL[3])
            s.text(640,207,'(x,y) ↦ {x,y}',31,COL[3])
        if j==2:s.text(640,540,'K₅ × K₅  ⊂  F₂(X)   cannot embed in ℝ⁴',31,COL[1])
    elif k==618:
        s.box((205,195,871,518),COL[0])
        for i,(x,y) in enumerate([(391,410),(520,305),(711,450),(758,267)]):
            s.dot(x,y,5,COL[1]);s.box((x-29,y-24,x+29,y+24),COL[1])
        if j:
            p=[(207,357),(443,357),(453,417),(607,418),(640,365),(875,365)]
            for i in range(min(5,int(1+5*u))):s.line(p[i],p[i+1],COL[3],7)
        if j==2:
            s.arrow((878,357),(1042,357),COL[2]);s.dot(1085,357,25,COL[3]);s.text(1085,410,'B',25)
    elif k in (622,623):
        x,y=624,350
        if k==622:a=tree(s,x,y,185)
        else:a=polygon(s,x,y,166,4)
        p,q=a[:2];s.dot(*p,15,COL[1]);s.dot(*q,15,COL[2])
        s.text(p[0]-28,p[1], 'p',33,COL[1]);s.text(q[0]+28,q[1],'q',33,COL[2])
        if j:
            route=(p,(x,y),q) if k==622 else (p,q)
            for i in range(len(route)-1):
                z,w=route[i:i+2];v=min(1,max(0,len(route)*u-i));s.line(z,(z[0]+v*(w[0]-z[0]),z[1]+v*(w[1]-z[1])),COL[3],8)
        if j==2:s.text(640,562,'dᴴ(Cₚ,Cq) = d(p,q) on the graph',28,COL[3])
    else:
        for i,a in enumerate(('A','B','C')):
            s.dot(260+380*i,249,29,COL[i]);s.text(260+380*i,189,a,28,COL[i])
        seq=([0,1,2]*4) if j==0 else ([0,1]*(3+j*2)+[2,0])
        for i,a in enumerate(seq):
            if i>len(seq)*u:break
            x=180+i*920/(len(seq)-1);s.dot(x,402,12,COL[a]);s.text(x,448,'ABC'[a],18,COL[a])
        s.line((157,402),(1120,402),GREY,1)
        if j==2:s.text(640,555,'Remainder must be nondegenerate',23,GREY)
    s.cap(caps[j])
    return s.im
EPISODES.update({'m'+str(k):(lambda t,k=k:scene(t,k),24) for k in D})
if __name__=='__main__':main()
