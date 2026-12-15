from render_proof_series import *

TOTAL=37
def label(s,x,y,txt,n=24,c=WHITE):
    while s.d.textlength(txt,font(n,"r"))>1100:n-=1
    s.text(x,y,txt,n,c)
def card(s,x,y,w,h,txt,c=COL[0],n=23):
    s.box((x,y,x+w,y+h),c,"#0b1725",10)
    while s.d.textlength(txt,font(n,"r"))>w-18:n-=1
    s.text(x+w/2,y+h/2,txt,n,c)
def logic(t,id,topic,heads,caps,draw):
    s=Scene(id,topic,t,TOTAL)
    j=min(2,int(t/12))
    s.head(heads[j])
    draw(s,j,t-j*12,id)
    s.cap(*caps[j])
    return s.im

def trace(s,j,u,p):
    for i in range(4):
        x=290+i*218
        card(s,x-82,218,164,68,["Test V₁","Test V₂","Test V₃","Test V₄"][i],COL[i])
        good=((1,2,4,6),(2,3,4,5),(0,3,4,6),(1,4,5,6))[i]
        for k in range(7):
            if u>i*.8 or j:
                yy=331+27*k
                s.dot(x,yy,6,COL[i] if k in good else GRID)
    if j:
        s.box((188,427,1028,452),WHITE,None,6)
        s.text(186,440,"d₄",19,WHITE,"r","rm")
    if j==2:
        card(s,433,533,414,52,"Admissible ultrafilter ⇒ one f",COL[3])
    else:label(s,640,558,"One row must pass every selected local test",24)

def slices(s,j,u,p):
    s.box((154,209,871,498),GREY,"#101b2a")
    for i in range(7):
        x=203+100*i
        goal=307+28*math.sin(i)
        color=COL[0] if j else COL[i%5]
        s.line((x,236),(x,465),GRID,2)
        for d in (-21,0,21):s.dot(x,goal+d,7,color)
    label(s,504,458,"same window V works for all k ∈ K",23,COL[0])
    if j:
        s.arrow((884,345),(963,345),GREY)
        card(s,969,273,204,61,"value at x > 2ε",COL[3])
        card(s,969,365,204,61,"exterior value ≤ ε",COL[1])
    if j==2:label(s,640,553,"Pull back metric basic sets; restrict to the uniform window.",23)

def cube(s,j,u,p):
    for i in range(5):
        x=174+143*i
        card(s,x,236,113,60,f"A{i+1}",COL[i])
        s.line((x+55,306),(x+55,385),GREY)
        card(s,x,394,113,63,f"Cl A{i+1}",COL[i])
    s.box((153,374,865,474),GREY,None)
    card(s,920,239,232,65,"I = {2, 4, …}",COL[1])
    if j:
        s.arrow((965,326),(736,374),COL[1])
        s.arrow((966,351),(390,375),COL[1])
    if j==2:label(s,640,553,"h lies in every closure indexed by I; evaluate h at x.",24,COL[0])
    else:label(s,640,553,"The compact cube contains pointwise limits",24,COL[0])

def labels(s,j,u,p):
    for i in range(4):
        x=230+210*i
        s.box((x,226,x+151,451),COL[i],"#111c28")
        s.text(x+75,258,f"A{i}",26,COL[i])
        for k in range(5):s.dot(x+40+(k%3)*36,315+(k//3)*51,8,COL[i])
    if j<2:
        s.arrow((512,315),(514,372),COL[1],4)
        label(s,640,523,"If defined inside A, the chosen witness and its image get the same label.",23)
    else:
        s.line((555,500),(809,500),COL[1],4)
        s.text(640,548,"Label 1 present in I, absent in J: no embedding.",24,COL[1])

def carrier(s,j,u,p):
    s.line((204,259),(533,259),COL[0],6)
    s.line((744,259),(1056,259),COL[1],6)
    label(s,368,203,"an interval",26,COL[0]);label(s,900,203,"representative J",26,COL[1])
    if j:s.arrow((548,259),(731,259),GREY)
    for i in range(15):
        x=224+(i*67)%321
        s.dot(x,421+int(math.sin(i)*35),6,COL[0])
    for i in range(8):
        x=765+(i//4)*155+(i//2%2)*65+(i%2)*17
        s.line((x,423),(x+5,423),COL[1],6)
    if j:s.arrow((548,419),(734,419),GREY)
    label(s,390,493,"empty interior",24,COL[0])
    label(s,900,493,"subset of null Cantor carrier D",23,COL[1])

def fibre(s,j,u,p):
    dep=1+j
    for k in range(dep+1):
        y=164+k*96
        for a in range(2**k):
            x=100+1080*(a+.5)/2**k
            if k:
                px=100+1080*(a//2+.5)/2**(k-1)
                s.line((px,y-96),(x,y),COL[1] if a==int("101"[:k],2) else GRID,4)
            s.dot(x,y,9,COL[1] if k and a==int("101"[:k],2) else COL[0])
            if k:s.text(x,y+23,format(a,f"0{k}b"),15,GREY,"m")
    if j==2:
        s.line((294,555),(975,555),COL[0],4)
        for v in (294,975):s.dot(v,555,7,COL[0])
        s.dot(720,555,11,COL[1])
        s.text(245,555,"0",20);s.text(1024,555,"1",20)
        s.text(718,521,"h(x) = 0.101…",23,COL[1])

def ray(s,j,u,p):
    s.box((940,221,1127,466),COL[2],"#161629")
    label(s,1034,345,"Souslin remainder",20,COL[2])
    s.arrow((124,383),(939,383),GREY)
    for a in range(11):
        s.dot(157+69*a,383,7,COL[0])
    s.box((280,296,660,433),COL[1],None)
    for x in (280,660):s.dot(x,383,12,COL[1])
    if j:s.line((545,384),(754,384),COL[3],6)
    if j==2:
        label(s,649,521,"Off the remainder: rational witness. In the remainder: ccc.",22)
    else:label(s,469,477,"Bounded interval with rational frontier",22,COL[1])

def rects(s,j,u,p):
    labs=("1","2","3","4","5","6","7")
    for i,l in enumerate(labs):
        x=297+107*i
        for k,y in enumerate((265,395)):
            card(s,x-36,y-30,72,60,l,COL[k] if i in ((2,3,4,5,6) if k==0 else (0,2,5)) else GREY)
    label(s,179,265,"Group",24,COL[0])
    label(s,179,395,"Space",24,COL[1])
    if j:
        s.line((832,299),(832,364),COL[3],5)
        label(s,640,505,"A late index common to both coordinates",24,COL[3])
    if j==2:label(s,640,548,"β(G × X) ≅ βG × βX",27,COL[0])

def chain(s,j,u,p):
    for i in range(6):
        x=266+i*147
        y=454-i*42
        s.line((x-40,y),(x+67,y),COL[i%5],5)
        s.dot(x+15,y,8,COL[i%5])
        s.text(x+15,y-27,["f₀","f₁","f₂","…","fα","…"][i],24)
    if j:
        s.box((184,338,688,496),COL[0],None)
        label(s,640,527,"A bounded initial segment can be separated from the tail.",23)
    if j==2:
        label(s,640,566,"Uncountable λ-set ⇒ not Fσ ⇒ complement not Polish.",24,COL[1])

DATA={
"m1461":("SEPARABLE UNIVERSALS",("Local uniform tests","A common index for finitely many tests","Recover the universal"),(
("Fix a sequence of trial functions dᵢ. Each target f sets neighborhood tests.","On V at scale n, a passing function has uniform error at most 2⁻ⁿ."),
("Index sets of passing functions have the finite intersection property.","They extend to an ultrafilter; local uniform agreement determines f uniquely."),
("Admissible ultrafilters form a subspace of βℕ containing the dense principal points.","Clopen neighborhoods fix a shared test, giving joint continuity of evaluation.")),trace),
"m1463":("ZERO-SET UNIVERSALS AND METRIZATION",("Uniform control across the compact slice","Separate a point from the exterior","Assemble a locally finite base"),(
("Compactness of K gives one window near (x,s) controlling all k at once.","Use a countable base of S and choose one representative sᵥ per window."),
("A zero-set section vanishes off the open set and is nonzero at x.","In the controlled window the uniform slice Φᵥ keeps that separation."),
("Pull back locally finite metric base layers and restrict them to controlled windows.","Countably many layers give a σ-locally finite base; Nagata–Smirnov applies.")),slices),
"m1464":("LINDELÖF–SIGMA UNIVERSALS",("Countable families with local control","Close the families in the pointwise cube","Recover joint evaluation"),(
("For each zero set choose f and indices containing f with arbitrarily small local oscillation.","Necessity comes from a compact carrier and its countable outer network."),
("Take pointwise closures of Aₙ. Pair h with a usable index set I.","Require h ∈ Cl Aₙ for each n∈I; this is closed in the compact × second-countable product."),
("Local oscillation survives in the pointwise closure, and n∈I is clopen.","These controls make evaluation jointly continuous on the parameter space.")),cube),
"m1474":("SUBSPACE EMBEDDABILITY",("Partition a continuum-sized subset","Reserve a label witness for each map","Reflect inclusion by embeddability"),(
("At each stage assign fresh points to a label. There are continuum many requirements.","Lavrentiev’s theorem reduces arbitrary embeddings to partial homeomorphisms."),
("For each map h and label i, choose x in Aᵢ with no image in A outside Aᵢ.","Each fresh choice avoids the previous assignments and their preimages."),
("If i belongs to I but not J, its reserved witness blocks an embedding into the J-union.","Each continuum-sized principal ideal therefore contains the full powerset order.")),labels),
"m1476":("ONE FIXED REPRESENTATIVE FAMILY",("Two kinds of subsets of the line","Code clopen membership by bits","Preserve both directions"),(
("A set with interior is mutually embeddable with one fixed interval J.","For a set with empty interior, choose dense cut points outside the set."),
("Intervals with those cut endpoints give a countable clopen base.","Membership bits embed the space in Cantor space, hence in a fixed dimension-zero copy D."),
("Mutual embeddability with the representative preserves every comparison.","All subsets of D are measurable; this family is not claimed to be Borel-only.")),carrier),
"m1510":("FACTORIZATION THROUGH A PRODUCT",("Split open sections into a binary tree","Recover every pattern on each fibre","Keep the base, add the coordinate"),(
("The credited Gutev–Valov splitting theorem gives disjoint siblings inside each open section.","At each depth every section still meets every fibre of the open map f."),
("Use disjoint closures to define continuous bit observations uₙ.","Compactness of each fibre realizes the nested finite prefix tests simultaneously."),
("Decode the observations by a uniformly convergent binary series, obtaining h.","The map x ↦ (f(x),h(x)) is onto Y × [0,1] and keeps f as its first coordinate.")),fibre),
"m1511":("A CONTINUOUS SCALAR ON EVERY FIBRE",("Prescribe a desired binary expansion","All finite prefixes occur","Decode one common point"),(
("Fix a fibre and the bits of any target t ∈ [0,1].","Use the credited disjoint-section splitting to organize all finite prefixes."),
("The points realizing successive prefixes form decreasing nonempty closed subsets.","Their compact intersection realizes the entire chosen expansion."),
("The uniformly convergent sum Σ 2⁻⁽ⁿ⁺¹⁾uₙ gives one continuous h.","Its restriction to each fibre is onto [0,1], including both endpoints.")),fibre),
"m1523":("THE SUSLIN HYPOTHESIS",("A separable ray and its remainder","Count connected witnesses","Two outcomes, depending on SH"),(
("If SH fails, use the credited ray compactification with a nonseparable Souslin remainder.","Its dense half-line makes the compactification separable and connected."),
("A nondegenerate continuum touching the ray must cross a rational frontier.","Disjoint continua off the remainder charge distinct rational points."),
("Inside the remainder, disjoint ordered intervals are countable by ccc.","Under SH every Suslinian continuum is metrizable; thus the assertion is equivalent to SH.")),ray),
"m1542":("PRODUCT COVERING DIMENSION",("Choose rectangles inside the open tests","Synchronize two accumulation tests","Pass through compactifications"),(
("For each nonempty open Wₙ in G×X choose a nonempty open rectangle Uₙ×Vₙ inside.","A pseudocompact group supplies a subsequence whose Uₙ meet every neighborhood eventually."),
("Along that subsequence, pseudocompactness of X gives arbitrarily late Vₙ hits.","An eventual hit condition and a cofinal hit condition meet at one common row."),
("The product is pseudocompact; Glicksberg identifies its Stone–Čech compactification.","Morita’s compact product inequality yields dim(G×X) ≤ dim G + dim X.")),rects),
"m1566":("COMPLEMENT FUNCTION SPACES",("Build an eventual-increasing chain","Separate each countable subset","Test the Polish complement"),(
("Recursively construct a strictly eventual-increasing ω₁-chain in Baire space.","Embed this uncountable λ-set in Cantor space."),
("Each countable subset of the chain lies below a countable stage.","The bounded initial segment can be separated from the tail, giving relative Gδ sets."),
("The λ-set is not Fσ, so its complement is not Polish and Cₖ is not stratifiable.","For |X|<𝔟 the universal assertion holds exactly when 𝔟=ℵ₁.")),chain)
}
EPISODES.update({p:(lambda t,p=p:logic(t,p,*DATA[p]),TOTAL) for p in DATA})
if __name__=="__main__":main()
