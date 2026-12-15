from render_proof_series import *

D=37
CFG={
"m188":("THE COMPACT-AVOIDANCE GAME","A chosen sequence must avoid every box",
["Each compact K gives one box of losing choice sequences.","Its row-n coordinates are exactly the indices j for which C(n,j) meets K.",
"A sequence outside every box gives a Rothberger selection in the upper Fell hyperspace."],
"box","Compact unions give the same selection in every finite power.",
"The correspondence with the game uses Scheepers’ theorem."),
"m213":("TWO SELECTION PRINCIPLES","Use finite powers in the Miller model",
["Start with a set satisfying Ufin(O,Ω). In particular it is Menger.","Under the Miller-model product theorem, each finite power is Menger.",
"Partition the cover rows by tuple size, then use selected powers Uᵏ to capture finite sets."],
"power","The reverse implication follows from increasing finite unions in ZFC.",
"Under CH, Peng separates the properties. In the Miller model they coincide."),
"m214":("FROM HUREWICZ TO FINITE CAPTURE","Make all the points use one column",
["Intersect the first n cover rows at each column m. Each point is eventually in these intersections.",
"Use Hurewicz thresholds to choose a nested interval of good columns for each point.",
"The last interval supplies one original cover member containing the entire finite set."],
"interval","Handle each finite cardinality on its own infinite block of cover rows.",
"The thresholds bound finite selections. No additional set-theoretic hypothesis is needed."),
"m273":("ORDINARY VS GROUPABLE SELECTION","The mixed rectangle obstructs ordinary selection",
["Under CH, take two γ-sets X and Y whose product is not Menger.",
"Their tagged union is Hurewicz and Rothberger, giving the book’s grouped property.",
"Its mixed rectangle is closed. The square is not Menger, excluding ordinary Ω-selection."],
"tag","Under Borel’s conjecture, Rothberger sets of reals are countable.",
"The two classes agree there and differ under CH: relative independence."),
"m229":("BOREL GAMMA SELECTION UNDER MA","One forcing condition is a stem and a finite set",
["A stem records finitely many chosen cover indices. Its finite set records points to protect.",
"Extend the stem using a cover set containing all the previously protected points.",
"A filter meeting the dense requirements yields choices eventually containing each point."],
"stem","Stems are countable in number; conditions with one stem have common extensions.",
"MA for σ-centered orders gives the selector when ℵ₁ < c; the CH case uses m298."),
"m234":("CLOSED-LAYER PADDING","Pad a cover outside the current closed layer",
["Write the subspace Y as an increasing union of closed layers Fₙ.",
"If a row has no set covering its layer, extend each set and add the open complement of Fₙ.",
"Use the ambient finite selection. Late rows contain the marked points only through original sets."],
"layers","If infinitely many rows already cover their layers, choose on those rows directly.",
"Finitely many early selected sets can be excluded by adding a missed point for each."),
"m235":("ONE SELECTION PER GAMMA-COVER","One late choice captures the entire finite test",
["Use the same increasing closed layers and pad each open cover set outside its layer.",
"Apply S₁(Γ,Ω) in X: choose one padded open set per row.",
"Force the capture to a late row by adding a missed point for every early choice."],
"layers","On a late layer, padding adds none of the original test points.",
"If infinitely many rows already cover their layers, one choice on each suffices."),
"m239":("TWO GAMMA-SETS UNDER CH","Opposite completions control disagreements",
["The same partial assignment generates two bit strings by filling its free positions with 0 and 1.",
"Along one CH chain, thin the free sets and use finite prefix tests to meet each scheduled γ task.",
"Free positions can be placed above any prescribed sequence of bounds."],
"bits","The nth disagreement is continuous as a function of the pair: a finite prefix determines it.",
"Choosing a pair above every row bound defeats Menger selection, hence Rothberger selection."),
"m240":("A GERLITS–NAGY SPACE WITH A BAD SQUARE","Tag both factors inside one space",
["Under CH, place the two γ-sets in disjoint clopen Cantor cylinders.",
"Use even and odd rows for Rothberger selection, and join the two finite Hurewicz selections in each row.",
"The union has both properties. Its square has a closed mixed rectangle X × Y."],
"tag","That rectangle is not Menger by the disagreement enumeration of m239.",
"Closed heredity transfers the failure to the square. Under Borel’s conjecture the factors are countable."),
"m244":("ADDITIVITY OF FINITE OMEGA-SELECTION","The outcome changes with the model",
["A countable union of Menger spaces is Menger: assign infinitely many rows to each summand.",
"In the Miller model its finite powers are Menger, which gives Sfin(Ω,Ω).",
"Under CH, two tagged γ-sets give a mixed rectangle whose disagreement map defeats finite capture."],
"power","For the CH obstruction, a finite test has bounded disagreements in a suitable neighborhood.",
"Any finite row selections have bounds, and one mixed pair can exceed all of them.")
}

def label(s,x,y,text,size=24,color=WHITE):
    s.text(x,y,text,size,color)
def card(s,x,y,w,h,text,col):
    s.box((x,y,x+w,y+h),col,"#0c1825",13)
    label(s,x+w/2,y+h/2,text,24,col)
def diagram(s,style,stage,t,p):
    a,b,c,d=COL[:4]
    p0=max(0,t-stage*10)
    if style=="box":
        for i in range(4):
            label(s,183,243+i*73,f"Row {i+1}",20)
            for j in range(8):
                x=310+j*90;y=243+i*73;inside=j in {(i+1)%8,(i+3)%8,(i+4)%8}
                s.dot(x,y,11,b if inside else GRID)
                if j==(i+3 if i!=2 else 7)%8 and i<=int(1+p0/2):s.box((x-24,y-24,x+24,y+24),a)
        label(s,640,556,"Orange: compact intersects K.  Cyan choice: at least one must miss K.",22)
    elif style=="power":
        for j,k in enumerate((1,2,3)):
            x=167+355*j
            card(s,x,203,243,75,f"Rows for size {k}",COL[j])
            for i in range(k):
                s.dot(x+121+58*(i-(k-1)/2),365,13,COL[j])
            label(s,x+121,440,("U","U²","U³")[j],32,COL[j])
            if stage>0:s.arrow((x+121,293),(x+121,333),GREY)
        label(s,640,533,"One selected Uᵏ containing the tuple means one U contains all k points.",22)
    elif style=="interval":
        intervals=((268,1048),(402,948),(540,814),(663,752))
        for j,(l,r) in enumerate(intervals):
            y=224+85*j
            label(s,206,y,f"Test point {j+1}",20)
            if j<=stage+int(p0/2):
                s.line((l,y),(r,y),COL[j],8);s.dot(l,y,8,COL[j]);s.dot(r,y,8,COL[j])
        if stage>=2:s.line((682,196),(682,528),WHITE,2);label(s,682,555,"common column m",22)
    elif style=="tag":
        x,y,sz=454,189,164
        for row in range(2):
            for col in range(2):
                mixed=row!=col; color=b if mixed else a
                s.box((x+col*sz,y+row*sz,x+(col+1)*sz-5,y+(row+1)*sz-5),color,"#2e201e" if mixed and stage>0 else "#0c1825")
                label(s,x+col*sz+80,y+row*sz+80,("X","Y")[row]+" × "+("X","Y")[col],25,color)
        label(s,272,272,"Tag X",27,a);label(s,272,408,"Tag Y",27,c)
        if stage==0:label(s,1004,368,"Disjoint clopen copies",23)
        else:label(s,1014,368,"Mixed rectangle",24,b)
        label(s,640,567,"The square of the tagged union separates into four clopen rectangles.",21)
    elif style=="stem":
        for j in range(7):
            x=284+101*j;active=j<min(7,stage*2+2+int(p0/4))
            card(s,x,240,77,62,str((j*7+3)%11) if active else "…",a if active else GREY)
        label(s,640,187,"finite stem: cover index for each assigned row",24)
        for j in range(4):
            if j<=stage+int(p0/5):
                x=386+166*j;s.dot(x,427,14,COL[j]);label(s,x,471,f"point {j+1}",21,COL[j])
        label(s,640,530,"New entries must cover the points already recorded.",24)
    elif style=="layers":
        for j in range(4):
            dx=42*j;dy=23*j
            s.box((246+dx,206+dy,1034-dx,557-dy),COL[j],"#0c1725" if j==0 else None)
            label(s,1010-dx,223+dy,("F₄","F₃","F₂","F₁")[j],18,COL[j])
        for j,(x,y) in enumerate(((580,354),(655,403),(730,365))):s.dot(x,y,11,b)
        if stage==1:
            s.box((514,322,793,445),b);label(s,653,472,"inside Fₙ: keep only the original trace",21,b)
            label(s,626,179,"outside Fₙ: include the entire open complement",22,a)
        elif stage>1:
            s.box((514,322,793,445),b);label(s,653,472,"finite test E inside a late layer",21,b)
        else:label(s,640,478,"closed layers increase to Y",24)
    elif style=="bits":
        for row in range(2):
            label(s,193,260+137*row,("Fill with 0","Fill with 1")[row],22)
            for j in range(9):
                free=j in (2,5,8);x=273+92*j;y=226+137*row
                card(s,x,y,72,66,str(row if free else (1 if j in (1,4,6) else 0)),b if free else GREY)
        if stage>0:
            for j in (2,5,8):
                x=309+92*j;s.line((x,300),(x,353),b,4)
        label(s,640,548,"Highlighted columns are free coordinates. Their positions enumerate the disagreements.",22)

def selections(t,p):
    series,head,steps,style,last,credit=CFG[p]
    s=Scene(p,series,t,D)
    stage=min(2,int(t/10))
    s.head(head if t<30 else ("Result" if p in ("m213","m273","m244") else "What the construction proves"))
    if t<30:
        diagram(s,("tag" if p=="m244" and stage==2 else style),stage,t,p)
        s.cap(steps[stage])
    else:
        end={
            "m188":"No winning strategy for ONE ⇔ upper Fell Rothberger",
            "m213":"Ufin(O,Ω) = Sfin(Γ,Ω) is independent",
            "m214":"Ufin(O,Γ) implies Sfin(Γ,Ω)",
            "m273":"S₁(Ω,Ω) = S₁(Ω,O^(ω-gp)) is independent",
            "m229":"Under MA, an uncountable Borel γ-set exists",
            "m234":"Sfin(Γ,Ω) is hereditary to Fσ subspaces",
            "m235":"S₁(Γ,Ω) is hereditary to Fσ subspaces",
            "m239":"Under CH, two γ-sets can have a non-Menger product",
            "m240":"Under CH, a Hurewicz–Rothberger set can have a non-Menger square",
            "m244":"Countable additivity in the Miller model; failure under CH"
        }[p]
        s.box((115,227,1165,487),COL[0],"#0b1825")
        label(s,640,353,end,30,COL[0])
        s.cap(last,credit)
    return s.im

EPISODES.update({p:(lambda t,p=p:selections(t,p),D) for p in CFG})
if __name__=="__main__":main()
