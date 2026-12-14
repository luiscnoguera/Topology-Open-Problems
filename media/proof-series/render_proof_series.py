#!/usr/bin/env python3
"""Full-width visual proofs for project solutions; requires Pillow and FFmpeg."""
import argparse, math, os, subprocess
from functools import lru_cache
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

W,H,FPS=1280,720,24
COL=("#60e8ff","#ffab6c","#aaa2ff","#79efa4","#ff79ab")
BG="#000000"
GREY="#8794aa"
GRID="#263143"
WHITE="#f5f7fb"

@lru_cache(None)
def font(size,style):
    f={"r":"DejaVuSans.ttf","m":"DejaVuSansMono.ttf","s":"DejaVuSerif.ttf"}
    return ImageFont.truetype(str(Path(os.getenv("ANIMATION_FONT_DIR",
        "/usr/share/fonts/truetype/dejavu"))/f[style]),size)

def ease(x):
    x=max(0,min(1,x));return x*x*(3-2*x)

class Scene:
    def __init__(self,id,topic,time,total):
        self.im=Image.new("RGB",(W,H),BG);self.d=ImageDraw.Draw(self.im)
        self.text(640,26,id+"   /   "+topic,16,GREY,"m")
        self.line((75,121),(1205,121),GRID,1)
        self.line((98,611),(1182,611),GRID,1)
        self.text(1213,686,"LUIS NOGUERA",14,GREY,"m","rm")
        self.line((65,703),(1215,703),GRID,2)
        self.line((65,703),(65+1150*time/total,703),COL[0],2)
    def text(self,x,y,s,n=25,c=WHITE,k="r",anchor="mm"):
        self.d.text((x,y),s,fill=c,font=font(n,k),anchor=anchor)
    def line(self,a,b,c=GRID,w=2):
        self.d.line((a,b),fill=c,width=w)
    def dot(self,x,y,r,c,outline=None):
        self.d.ellipse((x-r,y-r,x+r,y+r),fill=c,outline=outline,width=2)
    def box(self,xy,c=GRID,fill=None,r=14):
        self.d.rounded_rectangle(xy,r,fill=fill,outline=c,width=2)
    def arrow(self,a,b,c=GREY,w=3):
        self.line(a,b,c,w)
        q=math.atan2(b[1]-a[1],b[0]-a[0])
        self.d.polygon((b,(b[0]-15*math.cos(q-.42),b[1]-15*math.sin(q-.42)),
                           (b[0]-15*math.cos(q+.42),b[1]-15*math.sin(q+.42))),fill=c)
    def head(self,s): self.text(640,75,s,43,WHITE,"s")
    def cap(self,a,b="",c=WHITE):
        self.text(640,640,a,21,c)
        if b:self.text(640,673,b,16,GREY)

def m1585(t):
    s=Scene("m1585","CONNECTED QUOTIENT IMAGES",t,44)
    if t<11:
        s.head("Connect the local pieces")
        pts=[(262,440),(440,350),(631,445),(805,341),(995,413),(625,249)]
        edges=[(0,1),(1,2),(2,3),(3,4),(1,5),(5,3)]
        for j,(a,b) in enumerate(edges):
            if t>.4+.6*j:s.line(pts[a],pts[b],GREY,3)
        for j,(x,y) in enumerate(pts):
            if t<.4+.6*j:continue
            s.dot(x,y,48,"#2a3a51",COL[j%5]);s.text(x,y,("U₀","U₁","U₂","U₃","U₄","U₅")[j],31)
        if t>5:s.text(640,548,"Join two sets when they intersect",22,GREY)
        s.cap("Local compactness and paracompactness give a locally finite open cover",
              "with compact closures. This is its intersection graph.")
    elif t<20:
        s.head("Finite steps cover the whole graph")
        xy=[(630,341),(470,243),(451,429),(801,242),(807,448),(296,190),(255,370),(971,174),(1002,387)]
        edges=[(0,1),(0,2),(0,3),(0,4),(1,5),(2,6),(3,7),(4,8)]
        level=min(2,int((t-11)/1.5))
        for a,b in edges:
            if (1 if b<5 else 2)<=level:s.line(xy[a],xy[b],GREY,3)
        for i,(x,y) in enumerate(xy):
            depth=0 if i==0 else 1 if i<5 else 2
            if depth<=level:s.dot(x,y,20,COL[depth])
        s.text(640,545,"Countably many finite layers  →  countably many compact closures",22,WHITE)
        s.cap("Each set meets only finitely many others. Connectedness keeps the graph in one component.",
              "The source is σ-compact, so every continuous image is σ-compact.")
    elif t<36:
        s.head("Escape a purported compact cover")
        left, top, width, height = 321, 200, 147, 81
        s.text(105,161,"Compact sets",18,GREY,"m","lm")
        s.text(1131,161,"Coordinates",18,GREY,"m","rm")
        topcols=("1","2","3","4")
        for j,x in enumerate(topcols):s.text(left+width*(j+.5),161,"coord. "+x,17,GREY,"m")
        for i in range(4):
            y=top+i*height
            s.text(260,y+height/2,("K₁","K₂","K₃","K₄")[i],27,COL[i],"s","rm")
            for j in range(4):s.box((left+j*width+6,y,left+(j+1)*width-6,y+height-10),GRID)
            if t>=20+i*1.55:
                x=left+width*(i+.5); s.box((x-width/2+6,y,x+width/2-6,y+height-10),COL[i],"#111b2d")
                s.text(x,y+height/2-4,("≤ b₁","≤ b₂","≤ b₃","≤ b₄")[i],26,COL[i],"m")
            if t>=26+i*1.55:
                s.text(990,y+height/2-4,("x₁ > b₁","x₂ > b₂","x₃ > b₃","x₄ > b₄")[i],25,COL[i],"m")
        s.text(617,560,"⋱   The same choice for every n",23,GREY)
        s.cap("If ℝ^ℕ were covered by sets Kₙ, compactness would bound coordinate n on Kₙ.",
              "Use the product ℝ^ℕ; the table shows only its first four coordinates.") if t<26 else s.cap("Set xₙ = bₙ + 1. The single point x misses every Kₙ, one coordinate at a time.",c=COL[3])
    else:
        s.head("A connected k-space with no such source")
        s.text(640,304,"ℝ^ℕ",92,COL[0],"s")
        s.text(640,422,"Metrizable. Path connected. Not σ-compact.",26)
        s.cap("No continuous surjection exists, so no quotient map exists either.")
    return s.im

def tree(s,t):
    xx=lambda depth: 165+depth*153
    ys=(385,332,352,324,365,327,347)
    for depth in range(1,7):
        a=(xx(depth-1),ys[depth-1])
        b=(xx(depth),ys[depth]); c=(xx(depth),ys[depth]+((-1)**depth)*104)
        s.line(a,b,COL[0],3);s.line(a,c,GREY,2)
        s.dot(*a,6,COL[0]);s.dot(*b,6,COL[0])
        if t>=depth*.75 and depth in (1,2,4,5):
            s.dot(*c,10,COL[4])
        else:s.dot(*c,5,GREY)
    s.text(1025,297,"branch p",20,COL[0],"m")
    s.arrow((1098,346),(1151,346),GREY,2);s.dot(1170,346,7,WHITE)
    s.text(1170,307,"∞",28,WHITE,"s")
    s.text(331,538,"Selected nodes in different offshoots",23,COL[4],"r","lm")

def m1591(t):
    s=Scene("m1591","OPEN MAPS WITH FINITE FIBERS",t,51)
    if t<14:
        s.head("Thicken each isolated point into a finite fiber")
        for i in range(1,7):
            x=230+i*130
            if t<i*.55:continue
            s.text(x,550,str(i),22,COL[0],"m")
            s.arrow((x,493),(x,525),GREY,2)
            for j in range(i):
                y=465-j*36
                delete=t>=6 and j==0
                s.dot(x,y,9,None if delete else COL[0],COL[4] if delete else None)
            if t>=6 and i>=2:s.box((x-24,211,x+24,482),GRID)
        s.text(124,535,"target",18,GREY,"m")
        s.text(132,372,"source",18,GREY,"m")
        s.cap("An apex neighborhood may omit at most a fixed number k of points per fiber.",
              "Large fibers still project onto their labels. This makes the finite-to-one map open.") if t>=6 else s.cap("Start with a target having one nonisolated apex. Give its isolated labels growing finite fibers.")
    elif t<23:
        s.head("Compact subsets of the source are finite")
        for i in range(7):
            x=201+i*148
            for j in range(i+1):
                y=491-j*38
                chosen=(j==(i*3)%(i+1))
                s.dot(x,y,11 if chosen else 5,COL[4] if chosen else GRID)
            s.text(x,545,"F"+str(i),17,GREY,"m")
        s.text(641,198,"One selected point in each of infinitely many fibers",26,COL[4])
        s.cap("The apex can avoid the selector with omission budget one: it is closed and discrete.",
              "Every infinite set has such a selector, so no infinite set is compact.")
    elif t<44:
        s.head("The target defeats every countable k-network")
        tree(s,t-23)
        if t<30:s.cap("In the binary tree, the apex and any infinite branch form a compact set.",
                      "Apex neighborhoods contain all but finitely many nodes of each branch.")
        elif t<37:s.cap("Choose p nonisolated among branches meeting each relevant Nᵢ infinitely.",
                        "A countable family excludes only countably many isolated branch parameters.")
        else:s.cap("For each such Nᵢ, pick an offshoot node in Nᵢ, using a later divergence each time.",
                   "Delete those nodes. Each branch loses at most one, and p loses none.")
    else:
        s.head("No finite network subfamily can cover the branch")
        tree(s,7)
        s.cap("Any Nᵢ inside the resulting open set meets p in only finitely many nodes.",
              "The source has a countable k-network; its regular open finite-to-one image does not.")
    return s.im

def m117(t):
    s=Scene("m117","EXTENDING CONTINUOUS FUNCTIONS",t,44)
    if t<11:
        s.head("Freeze the tail, keep the first coordinates")
        n=min(7,2+int(t/1.9))
        for i in range(10):
            x=115+113*i;c=COL[0] if i<n else GREY
            s.box((x-45,251,x+45,337),c,"#101d28" if i<n else None)
            s.text(x,294,f"a{i+1}" if i<n else f"c{i+1}",27,c)
        s.text(640,435,"fₙ(a) = f(first n coordinates, then fixed anchors)",29)
        s.cap("Finite-coordinate extension gives a continuous Fₙ on the full product.",
              "Inside a sufficiently small cylinder, all late truncations stay close in f-value.")
    elif t<22:
        s.head("Give late errors a higher cost")
        s.line((180,485),(1110,485),GREY); s.line((180,485),(180,185),GREY)
        s.line((180,351),(1110,351),COL[1],2)
        s.text(172,351,"ε/2",23,COL[1],anchor="rm")
        for i,h in enumerate([227,187,152,120,94,70,54,46]):
            x=270+103*i
            if (t-11)*2<i:continue
            s.line((x,485),(x,485-h),COL[0],18)
            if h>134:s.line((x,351),(x,485-h),COL[1],18)
            s.text(x,514,str(i+1),17,GREY)
        s.text(640,568,"g(a) = sum of n × positive excess above ε/2",28)
        s.cap("Locally only finitely many bars contribute, so the cost g is continuous.",
              "A continuous majorant h on the full product rules out ε-errors at n > 2h/ε.")
    elif t<33:
        s.head("Blend between two safe truncations")
        val=(t-22)/11; s.line((220,333),(1060,333),GREY,4)
        for i in range(4):
            x=220+280*i;s.dot(x,333,10,COL[2]);s.text(x,391,("Fₖ₋₁","Fₖ","Fₖ₊₁","Fₖ₊₂")[i],31)
        x=435+400*val
        s.arrow((x,225),(x,310),COL[0],4)
        s.text(x,200,"t(x)",24,COL[0])
        s.text(640,520,"Interpolate with t(x) = 1 + 2 max(0,h(x))/ε",29)
        s.cap("Both neighboring truncations are safe on A. Interpolation agrees at integer boundaries.",
              "This gives a continuous approximation on the full product, accurate to ε on A.")
    else:
        s.head("Let the corrections converge")
        for j in range(6):
            x=230+150*j
            if t-33<j*.9: continue
            s.line((x,449),(x,449-240*.5**j),COL[j%5],27)
            s.text(x,490,("1","1/2","1/4","1/8","1/16","…")[j],22)
        s.text(640,554,"G₀ + H₀ + H₁ + ⋯   restricts exactly to f",29)
        s.cap("Correct the residual, clipping each correction by its geometric bound.",
              "The correction series converges uniformly on the ambient product.")
    return s.im

def m1593(t):
    s=Scene("m1593","SIGMA-CF QUASI-BASES",t,46)
    if t<12:
        s.head("One compact sequence, finitely many traces")
        s.line((225,360),(1090,360),GREY,3)
        s.dot(225,360,12,COL[0]);s.text(225,395,"x",25)
        for j in range(9):
            x=225+815*.72**j;s.dot(x,360,8,WHITE)
        for i,(w,c) in enumerate([(480,COL[0]),(330,COL[1]),(210,COL[2])]):
            if t>1.4+i*1.4: s.box((191,222+23*i,191+w,455-23*i),c)
        s.text(640,530,"K = {limit} ∪ {sequence terms}",28)
        s.cap("At a fixed level, only finitely many traces P ∩ K occur.",
              "Each trace from a P with x in its interior contains a tail. Take one common tail.")
    elif t<25:
        s.head("Choose one term from each row")
        for i in range(5):
            y=224+68*i;end=375+100*i
            s.text(end-38,y,f"v{i+1}",22,COL[0]);s.dot(end,y,7,COL[0])
            for j in range(6):
                x=end+315*.68**j;s.dot(x,y,7,COL[1] if j==min(i+1,5) and t-12>1.3*i else GREY)
        s.text(640,574,"Pick aᵢ in Bᵢ(vᵢ): one diagonal converges to x.",25)
        s.cap("To hit any neighborhood of x, pick a quasi-base member at a fixed level m.",
              "Eventually vᵢ lies in its interior and i ≥ m, so the chosen aᵢ lies there too.")
    elif t<35:
        s.head("Turn sequence tests into neighborhoods")
        seq=[("Compact traces",COL[0]),("Sequential space",COL[1]),("Fréchet–Urysohn",COL[2]),("Countable local base",COL[3])]
        for i,(label,c) in enumerate(seq):
            x=185+303*i
            if t-25<1.5*i:continue
            s.box((x-134,275,x+134,350),c,"#111928");s.text(x,312,label,21,c)
            if i:s.arrow((x-164,312),(x-138,312),GREY)
        s.text(640,493,"A double sequential closure collapses to a single one.",26)
        s.cap("Compact subspaces are metrizable; the k-space axiom makes the space sequential.",
              "The diagonal gives Fréchet–Urysohn, so the Bₙ(x) are actual neighborhoods.")
    else:
        s.head("Recover an open base")
        for i in range(4):
            x=236+270*i;y=367-25*i
            if t-35<1.15*i:continue
            s.box((x-125,y-82,x+125,y+82),COL[i],"#121d2b")
            s.text(x,y,f"Trace types {i+1}",23,COL[i])
        s.text(640,545,"Open interiors give a σ-CF base",29)
        s.cap("Infinitely many local types would yield a convergent sequence with infinitely many traces.",
              "Local finiteness of trace types passes to interiors. Mizokami’s criterion gives a metric.")
    return s.im

def p62(t):
    s=Scene("P62","CONSONANCE DETECTORS",t,42)
    if t<12:
        s.head("Encode an open set with two points")
        s.box((126,199,697,529),GREY)
        s.d.ellipse((199,236,566,485),fill="#15384b",outline=COL[0],width=3)
        s.text(383,356,"U",49,COL[0]);s.text(645,495,"X",27,GREY)
        s.dot(998,266,15,COL[0]);s.dot(998,457,15,COL[1])
        s.text(1047,266,"p",35,COL[0]);s.text(1047,457,"q",35,COL[1])
        s.arrow((449,313),(968,266),COL[0],4)
        if t>2:s.arrow((587,459),(968,457),COL[1],4)
        s.cap("In the Sierpiński pair, an open can contain p without q, never q without p.",
              "Send U to p and its complement to q. The indicator fᵤ is continuous.")
    elif t<27:
        s.head("Compress finitely many tests into one compact")
        s.d.ellipse((199,190,1080,506),fill="#122e3b",outline=COL[0],width=3)
        s.text(646,220,"U",32,COL[0])
        for i,(x,y) in enumerate([(410,338),(640,397),(864,327)]):
            if t-12>i*1.8:
                s.box((x-89,y-42,x+89,y+42),COL[i],"#081216")
                s.text(x,y,("K₁","K₂","K₃")[i],31,COL[i])
        if t>19:
            s.line((399,466),(878,466),GREY,2)
            s.text(640,553,"K = union of the compact sets tested on the p side",26)
        s.cap("If Isbell equals compact-open, a finite compact-open test fits inside the Isbell test at fᵤ.",
              "Tests that distinguish p from q force their compact sets to lie inside U.")
    else:
        s.head("Every open enlargement passes the test")
        for i,(xy,c) in enumerate([((139,171,914,528),COL[2]),((291,211,1002,497),COL[0]),((505,300,775,418),COL[1])]):
            s.d.ellipse(xy,fill=("#211c35",None,"#31271f")[i],outline=c,width=3)
        s.text(641,361,"K",48,COL[1]);s.text(880,262,"U",32,COL[0]);s.text(255,275,"V",28,COL[2])
        s.text(640,560,"K ⊆ V  ⇒  fᵥ passes  ⇒  V belongs to the compact family",26)
        s.cap("The same compact K works for every open V containing it.",
              "That is consonance. Without a strict pair, the anchored counterexample in P63 defeats detection.")
    return s.im

def p63(t):
    s=Scene("P63","ALEXANDROV TARGETS",t,44)
    if t<14:
        s.head("An open projection with no compact lift")
        for i,x in enumerate(range(263,1030,125)):
            s.line((x,265),(x,471),GREY,2)
            for j in range(5):
                if j<min(5,1+int(t*.85)):s.dot(x,274+40*j,6,COL[0] if i%2==0 else COL[2])
            s.dot(x,509,8,WHITE)
        s.text(640,209,"One uncountable fiber per Cantor label",28)
        s.text(640,554,"Open projection onto Cantor space",26)
        s.cap("Basic rectangles allow countably many second coordinates to be omitted.",
              "Every countable set is closed, so an infinite compact would contain an infinite closed discrete set.")
    elif t<24:
        s.head("The compact-family test cannot have a generator")
        s.line((185,505),(1095,505),GREY,3)
        for i,x in enumerate(range(235,1100,117)):s.dot(x,505,8,COL[2])
        for x,y in [(352,332),(585,271),(819,389)]:
            s.dot(x,y,14,COL[1]);s.arrow((x,y+21),(x,490),COL[1])
        s.text(640,211,"The compact family: opens meeting every fiber",28)
        s.cap("The Cantor base is compact, so finitely many open images suffice.",
              "A compact generator would have to meet every fiber. A finite set cannot.")
    elif t<36:
        s.head("Add one point that forces all values to agree")
        s.box((199,226,656,513),COL[0],"#112431");s.text(427,354,"X",53,COL[0])
        s.dot(741,354,16,COL[1]);s.text(741,403,"b",31,COL[1])
        s.box((149,192,788,549),GREY)
        end=1008
        s.dot(end,297,15,COL[2]);s.dot(end,465,15,GREY)
        s.arrow((762,354),(end-20,305),COL[1],4)
        s.arrow((526,328),(end-20,297),COL[0],4)
        s.text(1101,223,"Discrete target",20,GREY)
        s.cap("X stays open, so Y = X ∪ {b} is still nonconsonant.",
              "The only open neighborhood of b is Y: continuity into a discrete target forces a constant map.")
    else:
        s.head("One point already determines every open test")
        s.box((136,244,536,475),COL[0],"#13252f");s.text(336,345,"Isbell",37);s.text(336,405,"test the open preimage",22)
        s.box((744,244,1144,475),COL[1],"#302115");s.text(944,345,"Compact-open",37);s.text(944,405,"test the singleton {b}",22)
        s.text(640,355,"=",44,COL[2])
        s.cap("Every nontrivial Isbell test is the compact-open test at b.",
              "The discrete target is Alexandrov, yet equality does not force consonance.")
    return s.im

def m621(t):
    s=Scene("m621","DEFORMATION RETRACTIONS",t,45)
    th=1.5 if t<10 else 1.5+.7*ease((t-10)/9)
    u=th/2
    a=2.22
    p=.28
    if t>=20:
        b=ease((t-22)/12)
        a=math.acos((1-b)*math.cos(a)+b*math.cos(p-u))
    x,y,r=376,352,188
    pos=lambda z:(x+r*math.cos(z),y-r*math.sin(z))
    s.d.ellipse((x-r,y-r,x+r,y+r),outline=GRID,width=4)
    z,w=pos(u+a),pos(u-a)
    s.line(z,w,COL[2],3)
    s.dot(*pos(p),9,COL[3]);s.text(572,276,"p",25,COL[3])
    for xy,c in [(z,COL[0]),(w,COL[1])]:s.dot(*xy,13,c)
    s.text(374,582,"Unordered points on S¹",23,GREY)
    s.line((686,353),(1111,353),GREY,4)
    for xx in (686,1111):s.dot(xx,353,6,WHITE)
    s.text(898,284,"Allowed sums in the fiber zw = v",23)
    s.text(686,394,"−2u",24,GREY);s.text(1111,394,"2u",24,GREY)
    if t>=10:
        s.dot(898.5+212.5*math.cos(a),353,13,COL[0])
    if t>=20:
        target=898.5+212.5*math.cos(p-u)
        s.line((target,326),(target,381),COL[3],3)
        s.text(898,456,"Target sum:  p + v/p",25,COL[3])
    if t<10:
        s.head("Encode each pair by its product and sum")
        s.cap("The pair is recovered as the two roots of T² − (z+w)T + zw.",
              "Singletons count as repeated roots.")
    elif t<20:
        s.head("At fixed product, the sums fill a segment")
        s.cap("Write v = u² with |u| = 1. The pairs are u exp(±iα), with sum 2u cos α.",
              "The diagram shows the segment in coordinates along u.")
    elif t<36:
        s.head("Slide along the segment, keeping the product")
        s.cap("Interpolate the sum to p + v/p. The pair stays on the circle throughout.",
              "Pairs that already contain p are fixed. The formula uses no choice of square root.")
    else:
        s.head("A retraction without contractibility")
        s.cap("This is a strong deformation retraction onto the pairs containing p.",
              "The original circle has fundamental group ℤ and is not contractible.")
    return s.im

def m1414(t):
    s=Scene("m1414","COUNTABLE REGULAR AM SPACES",t,43)
    pts=[(240+77*i+((i*37)%42),210+((j*61+i*19)%310)) for i in range(10) for j in range(4)]
    anchor=(640,366)
    if t<13:
        s.head("Start with a crowded nodec space")
        s.box((112,174,1168,547),GREY)
        for i,(x,y) in enumerate(pts):s.dot(x,y,5,COL[0] if i%5 else COL[1])
        s.text(640,568,"Schematic view: the drawing is not the topology",18,GREY)
        s.cap("Van Douwen’s countable regular example has no isolated points.",
              "Its other key property: every nowhere dense subset is closed.")
    elif t<29:
        s.head("A sequence cannot reach a new limit")
        for j in range(8):
            x=anchor[0]+400*.72**j
            if t-13>.72*j:s.dot(x,366,8,COL[0])
        s.dot(*anchor,13,COL[1]);s.text(640,415,"x outside the range",23,COL[1])
        if t>20:
            s.box((662,309,1094,395),COL[2]);s.text(891,272,"Discrete range",24,COL[2])
        s.cap("In a Hausdorff space a sequence converging outside its range has a discrete range.",
              "A discrete subset is nowhere dense here, hence closed. It cannot approach x.")
    else:
        s.head("No metrizable subset can witness the closure")
        s.box((174,182,1106,547),GREY)
        for i,(x,y) in enumerate(pts):
            if math.hypot(x-640,y-366)>28:s.dot(x,y,6,COL[0] if i%6==0 else GREY)
        s.dot(*anchor,14,COL[1]);s.text(640,414,"x",23,COL[1])
        s.text(640,566,"Take A = X without x",27)
        s.cap("Crowdedness puts x in the closure of A. Metrizable subspaces must be discrete here.",
              "Every such subset of A is closed, so none has x in its closure. AM fails.")
    return s.im

def isbell(t, complete=False):
    s=Scene("m60" if complete else "m59","THE ISBELL TOPOLOGY",t,48)
    good=COL[0]; bad=COL[1]
    if t<11:
        s.head("A point above infinitely many rows")
        s.dot(640,198,11,WHITE);s.text(640,166,"∞",32)
        for i in range(5):
            y=269+64*i; s.text(208,y,f"Row {i+1}",19,GREY)
            for j in range(9):
                admitted=i>=1 and j>=((i*2)%4+2)
                s.dot(309+80*j,y,9,good if admitted and t>3 else GRID)
            s.text(1055,y,"…",24,GREY)
        s.cap("Each neighborhood of ∞ contains a tail of every sufficiently late row.",
              "Arens contour (Dolecki and Mynard). Clopen sets encode two-valued functions.")
    elif t<25:
        s.head("One row survives every finite deletion")
        for i in range(5):
            y=259+63*i; s.text(234,y,f"Row {i+1}",19,GREY)
            removal={1,3+i%4}
            for j in range(9):
                marked=j in removal
                active=i>=min(4,int((t-12)/2))
                s.dot(324+j*75,y,8,bad if marked and active else good)
            s.text(1055,y,"…",24,GREY)
        s.text(640,181,"Suppose each row had a finite forbidden deletion",26)
        s.cap("Delete those finite sets only in rows n ≥ N. The remaining open sets increase to X.",
              "Compactness of the test makes one stage pass, contradicting its forbidden deletion.")
    elif t<37:
        s.head("Finite indicators converge to a full row")
        k=min(10,max(1,int((t-25)*1.3)+1))
        for i in range(3):
            y=228+111*i
            s.text(212,y,("Finite F","Full row R","Test W")[i],24,GREY)
            for j in range(10):
                if i<2:s.dot(336+j*67,y,12,good if i==1 or j<k else GRID)
            if i<2:s.text(1060,y,"…",24,GREY)
        s.text(654,450,"W requires the complement to meet every row.",27,bad)
        s.cap("Every finite indicator of R passes the chosen neighborhood test at zero.",
              "Positive tests need only finitely many points; negative tests inherit the complement.")
    else:
        s.head("The Isbell space need not be Tychonoff" if complete else "The Isbell space need not be regular")
        s.box((228,201,958,518),good,"#091721");s.text(278,243,"W",34,good)
        s.box((436,282,831,448),COL[2]);s.text(641,318,"arbitrary neighborhood O",25,COL[2])
        s.dot(600,386,14,WHITE);s.text(600,424,"0",22)
        s.dot(1050,365,15,bad);s.text(1050,411,"indicator of R",22,bad)
        s.arrow((790,361),(1021,365),COL[2])
        s.text(1049,290,"in closure of O",19,bad)
        s.cap("Every O has a full-row indicator in its closure, but W excludes every full row.",
              ("Failure of regularity also rules out the book’s Tychonoff conclusion." if complete else
               "There is no neighborhood of zero whose closure stays inside W."))
    return s.im

def quotient(t, metric=False):
    s=Scene("m142" if metric else "m141","UPPER SEMICONTINUOUS IMAGES",t,46)
    def disk(x,y,r,variant=-1):
        s.d.ellipse((x-r,y-r,x+r,y+r),fill="#0f2435",outline=GREY,width=2)
        s.d.arc((x-r,y-r,x+r,y+r),180,360,fill=COL[0],width=6)
        for i in (-1,1):
            filled=(i==-1 and variant==1) or (i==1 and variant==2)
            s.dot(x+i*r,y,7,COL[1] if filled else BG,COL[1])
    if t<15:
        s.head("Collapse the endpoint ambiguity")
        for i,x in enumerate((290,640,990)):
            disk(x,342,118,i)
            s.text(x,511,("Neither endpoint","Left endpoint","Right endpoint")[i],24)
        if t>5:s.text(640,169,"One center  •  One open semicircle  •  Up to three variants",24,COL[0])
        s.cap("Record the disk and its open boundary semicircle as an indicator on the plane.",
              "Avilés and Krupski’s compact space Y distinguishes the permitted endpoint variants.")
    elif t<30:
        s.head("Countably many probes suffice in each center fiber")
        disk(394,350,145)
        for j in range(23):
            a=2*math.pi*j/23+.08
            s.dot(394+145*math.cos(a),350+145*math.sin(a),4,COL[3])
        if t>17:
            s.arrow((569,350),(713,350),COL[0])
            for j in range(6):
                s.box((747+j*53,312,790+j*53,379),GREY)
                s.text(768+j*53,345,"1" if j<3 else "0",25,COL[0],"m")
            s.text(894,427,"a countable binary code",22)
            s.text(894,479,"same code ⇒ same quotient point",21,COL[3])
        s.cap("Three differing coordinates certify that two indicators are not equivalent; the relation is closed.",
              "At a fixed center, a dense countable set of probes distinguishes different open semicircles.")
    else:
        s.head("A three-point multimap breaks preservation" if not metric else "Even compact metrizable values do not suffice")
        s.box((134,210,430,510),COL[0],"#0c1422");s.box((851,210,1147,510),COL[1],"#15131c")
        s.text(282,250,"Quotient X",28,COL[0]);s.text(999,250,"Original Y",28,COL[1])
        s.dot(282,371,14,COL[0])
        for i,y in enumerate((322,371,420)):
            if t>30+1.3*i:s.arrow((303,371),(978,y),COL[2],2)
            s.dot(999,y,12,COL[1])
        s.text(282,475,"X belongs to LΣ(≤ω)",19)
        s.text(999,475,"Y does not",22)
        s.text(625,297,"inverse fibers of q",23,COL[2])
        s.cap("The center map gives X a presentation with compact metrizable fibers.",
              ("The inverse of the closed quotient is onto and upper semicontinuous. Finite values are compact metrizable." if metric else
               "The inverse of the closed quotient is onto and upper semicontinuous, with at most three points per value."))
    return s.im

EPISODES={"m621":(m621,45),"m1414":(m1414,43),"P62":(p62,42),"P63":(p63,44),"m117":(m117,44),"m1593":(m1593,46),"m1585":(m1585,44),"m1591":(m1591,51)}
EPISODES.update({"m59":(isbell,48),"m60":(lambda t:isbell(t,True),48),"m141":(quotient,46),"m142":(lambda t:quotient(t,True),46)})
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("episode",choices=EPISODES)
    p.add_argument("-o","--output",type=Path);p.add_argument("--contact-sheet",type=Path)
    a=p.parse_args();f,dur=EPISODES[a.episode]
    out=a.output or Path(f"{a.episode}-visual-proof.mp4")
    if a.contact_sheet:
        sheet=Image.new("RGB",(1280,1080),BG)
        for i in range(6):
            sheet.paste(f((i+.55)*dur/6).resize((640,360),Image.Resampling.LANCZOS),(i%2*640,i//2*360))
        sheet.save(a.contact_sheet)
    args=["ffmpeg","-v","error","-y","-f","rawvideo","-pix_fmt","rgb24","-s",f"{W}x{H}",
          "-r",str(FPS),"-i","-","-an","-c:v","libx264","-preset","fast","-crf","23",
          "-threads","2","-pix_fmt","yuv420p","-movflags","+faststart","-metadata","artist=Luis Noguera",str(out)]
    with subprocess.Popen(args,stdin=subprocess.PIPE) as proc:
        for i in range(dur*FPS):proc.stdin.write(f(i/FPS).tobytes())
        proc.stdin.close()
        if proc.wait():raise SystemExit("FFmpeg failed")
if __name__=="__main__":main()

