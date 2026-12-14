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

def finite_cores(t):
    s=Scene("m144","FINITE CORES UNDER FORCING",t,44)
    a,b,c=COL[:3]
    if t<12:
        s.head("Closed tests pin down a finite core")
        s.box((224,205,807,490),a);s.box((443,164,1049,446),b);s.box((401,293,924,531),c)
        for x,y,label,z in [(256,234,"C₁",a),(995,191,"C₂",b),(901,494,"C₃",c)]:s.text(x,y,label,27,z)
        for x,y in [(550,350),(631,390),(713,325)]:s.dot(x,y,10,WHITE)
        s.text(550,322,"x",21)
        s.text(646,572,"F(x) = intersection of all closed tests containing x",25,a)
        s.cap("A countable closed family with finite cores encodes compact LΣ(<ω).",
              "The diagram is schematic. Finite intersections form an outer network by compactness.")
    elif t<32:
        s.head("An infinite core would give an infinite branch")
        ys=[216,328,440,542]
        for k,y in enumerate(ys):
            if k and t>=12+k*2:s.arrow((332,ys[k-1]+20),(332,y-21),GREY)
            if t>=12+k*2:
                s.dot(332,y,10,a);s.text(282,y,f"level {k+1}",20,GREY,"m","rm")
                for j in range(k+1):
                    x=477+j*154
                    s.box((x,y-28,x+122,y+28),COL[j%5],"#0b1722")
                    s.text(x+61,y,("a₀","a₁","a₂","a₃")[j],24)
        s.text(791,164,"Disjoint closed regions meeting the positive tests",22)
        s.cap("Every level records finitely many membership decisions and disjoint witness regions.",
              "Compactness recovers a common x and a distinct point in F(x) from each region.")
    else:
        s.head("A ground-model rank stops new branches")
        points=[(235,435),(487,363),(740,293),(989,219)]
        for i,p in enumerate(points):
            if i:s.arrow(p,points[i-1],c,4)
            s.dot(*p,12,a);s.text(p[0],p[1]+38,("smaller rank","rank","rank","larger rank")[i],23)
        s.text(640,525,"Proper extension strictly lowers ordinal rank.",29)
        s.cap("The tree has only finite lattice tests. The same rank works in a forcing extension.",
              "No infinite descending ordinal chain exists, so no interpreted core becomes infinite.")
    return s.im

def group_words(t):
    s=Scene("m167","ABSOLUTE RESOLVABILITY OF GROUPS",t,45)
    a,b,c,d=COL[:4]
    if t<13:
        s.head("Generate neighborhoods using finite words")
        for i in range(3):
            x=240+355*i
            s.box((x-112,261,x+112,441),COL[i],"#0c1521")
            s.text(x,301,("Slot (F, n)","Slot (F, n+1)","Slot (F∪{g}, n+1)")[i],23)
            s.text(x,385,("B(F,n)","u, v","u")[i],30)
        if t>3:
            s.arrow((487,352),(367,352),b);s.text(422,317,"uv",23,b)
        if t>7:
            s.text(640,523,"Also pass g u g⁻¹ into the shallower target slot.",25,c)
        s.cap("Start with the identity and a nonidentity label in each slot. Close under the word rules.",
              "Refinement and the word rules give a group topology. Exclude F minus the identity for Hausdorffness.")
    elif t<28:
        s.head("The word tests capture every topology")
        s.box((212,190,1068,544),a,"#081525");s.text(452,230,"chosen identity neighborhood U",26,a)
        for k in range(4):
            if t>13+k*1.8:
                s.box((338+45*k,280+24*k,962-45*k,500-24*k),COL[k%5]);s.text(803-45*k,300+24*k,f"depth {k}",17)
        s.dot(617,414,11,WHITE);s.text(612,446,"e",22)
        s.cap("In a given topology, shrink symmetric neighborhoods so they satisfy the word rules.",
              "Choose labels inside them. Induction puts all shallow word values inside U.")
    else:
        s.head("Split every translate with two colors")
        xs=[235+115*i for i in range(8)]
        for i,x in enumerate(xs):
            s.dot(x,334,16,a if i%3 else b)
        for (l,r,y),z in [((0,3,234),c),((2,6,404),d),((4,7,498),GREY)]:
            s.line((xs[l],y),(xs[r],y),z,4)
            for j in (l,r):s.line((xs[j],y),(xs[j],y+(18 if y<334 else -18)),z,3)
            s.text((xs[l]+xs[r])/2,y+(-30 if y<334 else 30),"translated word set",21,z)
        s.cap("A coloring splits every word set exactly when both colors are dense in every admissible topology.",
              "The criterion concerns nondiscrete topologies. If discrete is admitted, no nonempty group qualifies.")
    return s.im

def rank_colors(t):
    s=Scene("m172","COUNTABLE HAUSDORFF SQUARES",t,44)
    if t<15:
        s.head("Choose a fiber through each new center")
        for x in range(260,1041,130):s.line((x,178),(x,533),GRID,2)
        for y in (224,322,420,518):s.line((209,y),(1071,y),GRID,2)
        s.line((262,322),(847,322),COL[0],8);s.dot(390,322,12,COL[0]);s.text(370,292,"earlier center",21)
        s.dot(650,322,13,COL[1]);s.text(746,277,"new center",22,COL[1])
        if t>5:s.line((650,239),(650,491),COL[1],7);s.dot(650,322,12,WHITE)
        if t>9:s.line((782,420),(960,420),COL[2],7);s.dot(910,420,10,COL[2])
        s.cap("Neighborhoods are relative to horizontal or vertical fibers. The grid is schematic.",
              "Choose the perpendicular direction if an earlier closure already contains the new center.")
    elif t<29:
        s.head("Inside any open set, ranks keep rising")
        s.box((165,191,1115,511),GREY,"#0b1421");s.text(288,233,"any nonempty open W",21)
        pts=[(278+180*j,393-19*j) for j in range(5)]
        for i,p in enumerate(pts):
            if t>=15+i*2:
                if i:s.arrow((pts[i-1][0]+14,pts[i-1][1]),(p[0]-15,p[1]),GREY)
                s.dot(*p,12,COL[i]);s.text(p[0],p[1]+45,["r","r+1","r+2","r+3","r+4"][i],24,COL[i])
        s.cap("The intersection rules make the earlier parent unique.",
              "The relative neighborhood in W contains another point, whose rank is one higher.")
    else:
        s.head("Every open set sees every color")
        for i in range(16):
            x=193+i*60
            rank=i+1
            k=((rank+1)&-(rank+1)).bit_length()-1
            s.dot(x,344,10,COL[k]);s.text(x,396,str(rank),21,GREY)
        s.text(640,238,"Color of rank r = exponent of 2 dividing r + 1",28)
        s.text(640,515,"Each color recurs at arbitrarily large ranks.",27,COL[3])
        s.cap("The disjoint color classes are all dense. A crowded countable Hausdorff square is ω-resolvable.",
              "Fiber construction and rank coloring: Anton E. Lipin, Theorem 2.1.")
    return s.im

def group_transfer(t):
    s=Scene("m1411","COUNTABLE TIGHTNESS IS NOT ENOUGH",t,43)
    a,b,c,d=COL[:4]
    if t<12:
        s.head("Start with a missing closure witness")
        s.box((220,189,1060,530),GREY,"#0a1421")
        for i in range(39):
            th=i*2.399963;rad=18+218*(i/38)**.75
            x=640+rad*math.cos(th);y=363+.67*rad*math.sin(th)
            s.dot(x,y,6,a)
        s.dot(640,363,13,b);s.text(666,339,"x",29,b)
        s.cap("In van Douwen’s countable crowded nodec space, x is in the closure of the other points.",
              "Schematic: every discrete or metrizable subspace is closed, so neither kind can witness x.")
    elif t<28:
        s.head("Embed by evaluating continuous functions")
        for i,y in enumerate((216,343,470)):
            s.dot(241,y,12,COL[i]);s.text(198,y,("x","u","v")[i],24,COL[i])
            s.arrow((266,y),(434,y),GREY)
            s.box((453,y-39,1042,y+39),COL[i],"#0b1421")
            s.text(747,y,("h₁(x), h₂(x), h₃(x), …","h₁(u), h₂(u), h₃(u), …","h₁(v), h₂(v), h₃(v), …")[i],29)
        s.cap("Continuous real functions separate points from closed sets, so evaluation is an embedding.",
              "Use all continuous real functions, not just a countable list. Then take the generated subgroup.")
    else:
        s.head("The subgroup inherits the obstruction")
        s.box((191,187,1090,536),c,"#100c23");s.text(1037,223,"G",32,c)
        s.box((438,244,862,466),a,"#0a1524");s.text(493,277,"e[X]",23,a)
        for i in range(10):
            th=6.283*i/10;s.dot(650+162*math.cos(th),358+66*math.sin(th),6,a)
        s.dot(650,358,13,b);s.text(673,389,"e(x)",24,b)
        s.text(646,501,"Countably many finite integer lists",24)
        s.cap("The closure test at e(x) pulls back to the same test at x in the original space.",
              "The group is countable, hence countably tight, but fails both AM and AD.")
    return s.im

def tail_phase(t):
    s=Scene("m116","FROM BOUNDED TO UNBOUNDED EXTENSION",t,53)
    a,b,c,d=COL[:4]
    if t<14:
        s.head("Freeze the tail at two different anchors")
        for row,y in enumerate((246,378,510)):
            s.text(197,y,("Original","Anchor 0","Anchor 1")[row],22)
            for j in range(8):
                x=325+91*j; col=a if j<4 or not row else COL[row]
                s.box((x-31,y-30,x+31,y+30),col,"#0c1624")
                s.text(x,y,("x"+str(j+1)) if j<4 or not row else str(row-1),22,col,"m")
        s.line((647,187),(647,559),GREY,2)
        s.text(640,163,"keep the prefix  |  replace the tail",24)
        s.cap("Continuity on a product gives local uniform convergence of these truncations.",
              "A delayed budget records the running maximum in increments between zero and one.")
    elif t<28:
        s.head("Split the budget into two bounded signals")
        for i,y in enumerate((279,453)):
            for j in range(7):
                x=276+j*118
                size=(75-(j*29)%65) if i==0 else (16+(j*29)%65)
                s.box((x,y-size,x+68,y+3),COL[i],COL[i],3)
            s.text(188,y-16,("P₀","P₁")[i],33,COL[i])
        s.text(640,516,"The two accumulated phases add to H ≥ |f|.",26)
        s.text(640,187,"Transmit exp(i P₀) and exp(i P₁), not the unbounded phases.",25)
        s.cap("Both complex signals extend because their real and imaginary components are bounded.",
              "On its matching anchor, every omitted term of each signal is exactly zero.")
    elif t<42:
        s.head("A large tail leaves a detectable chord")
        center=(586,368);r=158
        s.d.ellipse((428,210,744,526),outline=GREY,width=3)
        theta=min(1.48,(t-28)*.22);p=(744,368);q=(586+r*math.cos(theta),368-r*math.sin(theta))
        s.line(p,q,b,5);s.dot(*p,12,a);s.dot(*q,12,b)
        s.text(786,371,"start",21,a)
        s.text(887,275,"first crossing of 1 radian" if theta>=1 else "accumulating phase",25,b)
        s.text(640,566,"Phase step ≤ 1, so the first crossing lies in [1, 2].",24)
        s.cap("If |f| is large, one channel still has a large tail after k = floor(|f|/2).",
              "Its chord is bounded away from zero before phase wrapping can hide it.")
    else:
        s.head("Build a majorant, then extend exactly")
        boxes=[(157,265,422,443),(507,265,773,443),(858,265,1123,443)]
        for j,box in enumerate(boxes):
            s.box(box,COL[j],"#0b1724");x=(box[0]+box[2])/2
            s.text(x,314,("Detect tails","Bound |f|","Recover f")[j],26)
            s.text(x,389,("oscillation dₖ","continuous h","h · extension of f/h")[j],20,COL[j])
            if j:s.arrow((boxes[j-1][2]+8,352),(box[0]-8,352),GREY)
        s.cap("The extended signals stabilize locally, so only finitely many tail penalties are active nearby.",
              "Their weighted sum gives h ≥ |f| on A. Extend bounded f/h and multiply back.")
    return s.im

def cover_transfer(t):
    s=Scene("m118","EXTENDING NORMAL COVERS IN PRODUCTS",t,45)
    a,b,c,d=COL[:4]
    if t<14:
        s.head("Two inputs for a global normal cover")
        s.box((165,217,585,489),a,"#091725");s.box((695,217,1115,489),b,"#21150e")
        s.text(375,279,"Whole product",29,a);s.text(905,279,"Finite prefixes",29,b)
        s.text(375,364,"C* embedding ⇒ C embedding",23)
        s.text(905,364,"Pᵞ embedding at each stage",23)
        s.text(640,543,"Goal: Pᵞ embedding of the entire countable product",26)
        s.cap("m116 supplies the real-function extension property on the full product.",
              "Finite stages extend normal covers under the separate hypotheses of Question 10.")
    elif t<30:
        s.head("Lift finite-slice covers, then trim")
        for i in range(3):
            x=190+i*320
            s.box((x,210,x+252,503),COL[i],"#101b29")
            s.text(x+126,255,("Slice A","Cover on X prefix","Pulled-back cover")[i],22)
            for j in range(3):
                xx=x+60+j*60; y=368+(-1)**j*37
                s.box((xx-40,y-33,xx+40,y+33),COL[j],None,18)
            if i:s.arrow((x-54,363),(x-8,363),GREY)
        s.text(640,560,"Trim each pullback by the full cozero extension of its U.",24)
        s.cap("Take a uniformly locally finite cozero refinement, then anchor coordinates beyond each prefix.",
              "Use the finite-stage extensions. Trimming ensures every trace on A refines its assigned U.")
    else:
        s.head("The countable layers cover A")
        s.box((171,190,1109,542),GREY,"#091427");s.text(1050,228,"X",28)
        for i in range(4):
            x=343+i*190
            s.box((x-115,317-i*12,x+110,442-i*12),COL[i],None,30)
        s.line((246,378),(1034,378),a,3);s.text(212,378,"A",27,a)
        s.dot(990,482,10,b);s.text(864,489,"add a cozero set off A",20,b)
        s.cap("Add a cozero set disjoint from A covering what the lifted layers miss.",
              "The resulting σ-locally finite cozero cover is normal. Transfer: Ohta and Yamazaki.")
    return s.im

def rank_square(t):
    s=Scene("m130","EXACT RANK DOES NOT MULTIPLY",t,47)
    a,b,c,d=COL[:4]
    if t<14:
        s.head("Split a real line, with some isolated middles")
        s.line((185,430),(1095,430),GREY,3)
        for i in range(6):
            x=247+i*156
            s.line((x,239),(x,429),GRID,3)
            s.dot(x,263,12,a);s.dot(x,370,12,b)
            if i in (1,3,4):s.dot(x,317,11,c)
            s.text(x,470,("⋯","s","⋯","t","u","⋯")[i],24)
        s.text(640,180,"Each real label has two ports, sometimes a middle.",25)
        s.cap("The natural label projection gives rank at most three. Rank two must omit a port at each middle.",
              "A closed network set omitting a port forces a one-sided gap at that label.")
    elif t<29:
        s.head("Each network set accounts for countably many gaps")
        s.line((180,369),(1100,369),GREY,3)
        for j in range(4):
            x=327+j*200
            s.line((x-94,369),(x,369),b,5);s.dot(x,369,11,c);s.dot(x-57,369,7,a)
            s.text(x,417,f"s{j+1}",19,c,"m")
        s.text(640,271,"Assign a different rational to each one-sided gap.",26)
        s.text(640,510,"Countable network × countably many gaps cannot cover the ℵ₁ middles.",22)
        s.cap("The gaps for a fixed network set and a fixed side give an injection into the rationals.",
              "So the lexicographic space really has exact rank three.")
    else:
        s.head("Seven points suffice on each partial graph")
        for i in range(3):
            for j in range(3):
                x=375+128*j;y=229+124*i
                active=i!=1 or j==1
                s.box((x-40,y-39,x+40,y+39),a if i!=1 else c if active else GRID,"#0b1523")
                s.dot(x,y,13,a if i!=1 else c if active else GRID)
        for i,label in enumerate(("lower port","middle","upper port")):s.text(283,229+124*i,label,20,GREY,"r","rm")
        s.text(914,287,"2 × 3 port rectangle",26,a)
        s.text(914,363,"+ 1 middle pair",26,c)
        s.text(914,471,"≤ 7, not exact 9",29)
        s.cap("On each graph, fixing the first label fixes the second. Moving the first approaches one of its ports.",
              "Countably many such graphs and their transposes cover all double-middle pairs.")
    return s.im

def tile_shape(t):
    s=Scene("m1056","QUASIPERIODIC TILING SPACES",t,43)
    if t<16:
        s.head("Take products of Sturmian interval tilings")
        def edges(alpha,lo,n):
            out=[lo]
            for j in range(n):
                bit=math.floor((j+1)*alpha)-math.floor(j*alpha)
                out.append(out[-1]+(106 if bit else 65))
            return out
        xs=edges((math.sqrt(5)-1)/2,273,8);ys=edges(math.sqrt(2)-1,206,4)
        for i in range(len(xs)-1):
            for j in range(len(ys)-1):
                if t>=.45*(i+j):
                    x,u=xs[i:i+2];y,v=ys[j:j+2]
                    s.d.rectangle((x,y,u,v),fill=("#1c4f6e","#502e69","#265449","#6f443a")[(u-x>90)*2+(v-y>90)],outline=GREY,width=2)
        if 7<t<15:
            s.line((xs[0]-25,(ys[1]+ys[2])/2),(xs[-1]+25,(ys[1]+ys[2])/2),COL[0],4)
            s.line(((xs[3]+xs[4])/2,ys[0]-22),((xs[3]+xs[4])/2,ys[-1]+20),COL[1],4)
        s.text(635,173,"Each box is a product of one tile from each coordinate.",23)
        s.text(640,556,"Schematic two-dimensional product. The construction works in every finite dimension.",20,GREY)
        s.cap("A coordinate line through tile interiors recovers its labeled interval tiling.",
              "Independent translations recover the product of the one-dimensional hulls.")
    elif t<32:
        s.head("Use equal stages in all coordinates")
        for i,x in enumerate((307,641,975)):
            for j,y in enumerate((320,430)):
                for dx in (-38,38):
                    s.d.ellipse((x+dx-38,y-31,x+dx+38,y+31),outline=COL[j],width=4)
                s.dot(x,y,6,WHITE)
            s.text(x,230,("Stage n","Stage n+1","Stage n+2")[i],25)
            if i:s.arrow((x-90,375),(x-242,375),GREY)
        s.text(640,522,"Each arrow is a product of homotopy equivalences.",26)
        s.cap("A Sturmian hull is represented by inverse stages of a two-loop graph W.",
              "Paired stages are products of W. The arrows displayed go from later stages to earlier ones.")
    else:
        s.head("The shape is a finite polyhedron")
        s.text(640,327,"Sh(X) = Sh((S¹ ∨ S¹)ᵈ)",52,COL[0],"s")
        s.text(640,455,"Cartesian products of canonical Sturmian tilings",26)
        s.cap("In the homotopy category the inverse system becomes the constant system Wᵈ.",
              "The product hull is also measure-theoretically equivalent to a toral Kronecker action.")
    return s.im

def coordinate_split(t, mode):
    a,b,c,d=COL[:4]
    title={281:"OMEGA TO LARGE",282:"OMEGA TO OMEGA",283:"TAU TO TAU",284:"TAU TO GAMMA"}[mode]
    s=Scene("m"+str(mode),"HEREDITARINESS  /  "+title,t,47)
    tau=mode>=283
    if t<14:
        s.head("A subset of integers becomes a point")
        rows=((1,0,1,1,1,0,1,0),(1,1,0,1,1,1,0,1),(1,0,1,0,1,1,1,0))
        indices=(0,4)
        for j in range(8):
            x=347+93*j
            s.text(x,199,str(j+1),22,GREY,"m")
            if j in indices and t>6:s.box((x-31,227,x+31,482),d,"#10271e")
        for i,r in enumerate(rows):
            y=267+91*i
            s.text(229,y,("Point A","Point B","Point C")[i],23)
            for j,v in enumerate(r):
                x=347+93*j
                s.dot(x,y,11,a if v else GRID)
        s.text(666,537,"Column n is the clopen set Vₙ = {A : n belongs to A}.",25)
        s.cap("The ambient space is the Cantor space of all subsets of the natural numbers.",
              ("In the chosen family, the rows are linearly ordered modulo finite exceptions." if tau else
               "Choose a free ultrafilter as the subspace. Finite intersections of its points are infinite."))
    elif not tau and t<34:
        if mode==281:
            s.head("Every proposed split misses a point on one side")
        else:
            s.head("A split fails even on a one-point test")
        cols=(0,1,0,1,1,0,0,1,0,1,0,1)
        for i,k in enumerate(cols):
            x=261+i*69;y=260 if not k else 454
            s.dot(x,y,14,(a,b)[k])
            s.text(x,y+38,str(i+1),17,GREY,"m")
            if t>20 and k==0:s.line((x,279),(x,307),a,3)
        s.text(171,259,"Cell I",25,a)
        s.text(171,451,"Cell J",25,b)
        if t>20:
            s.text(648,355,"If I belongs to the ultrafilter, I itself is a point of Y.",24,a)
            s.text(648,551,"No coordinate from J contains that point.",24,b)
        s.cap("A free ultrafilter contains exactly one cell of every partition of the integers into two.",
              ("The other side does not even cover Y, so it cannot be a large cover." if mode==281 else
               "The singleton {I} cannot be captured on the other side, so it is not an omega-cover."))
    elif mode==283 and t<34:
        s.head("Under CH, arrange to decide every split")
        for i in range(3):
            y=212+i*109
            s.text(243,y+21,("Earlier sets","Pseudointersection","Refine to one side")[i],22)
            for j in range(10):
                x=427+j*63
                if i==2 and j%3==1:fill=GRID
                else:fill=a if j%3!=1 or i==0 else b
                if i==0 and j<2:fill=GREY
                s.dot(x,y+24,10,fill)
        s.text(711,567,"One side meets the chosen point only finitely often.",24,b)
        s.cap("CH lets the construction list all partitions in ω₁ stages, with only countably many earlier sets at each stage.",
              "The centered earlier sets have a pseudointersection. Keep an infinite part inside one cell.")
    elif mode==284 and t<34:
        s.head("A gamma subcover would find a pseudointersection")
        for i in range(3):
            y=264+i*87
            s.text(248,y,("Tower set A₀","Tower set A₁","Tower set A₂")[i],23)
            for j in range(10):
                x=398+j*70; v=(j+i)%(i+4)!=0 and (j!=2 or i==0)
                s.dot(x,y,12,a if v else GRID)
        for j in (2,5,8):
            x=398+j*70
            s.box((x-26,229,x+26,504),b)
        s.text(700,549,"An infinite index set I would have to lie almost inside every tower set.",24,b)
        s.cap("If a gamma subcover existed, each point of Y would belong to all but finitely many selected columns.",
              "Keep refining below each infinite pseudointersection until none exists.")
    else:
        conclusions={281:("Splitting omega into large is not hereditary","No partition has two large subcovers."),
                     282:("Splitting omega into omega is not hereditary","No partition has two omega-subcovers."),
                     283:("The hereditary assertion is independent","CH: a counterexample  |  Tsaban’s model: hereditary"),
                     284:("Splitting tau into gamma is not hereditary","This coordinate cover has no gamma subcover.")}
        h,detail=conclusions[mode]
        s.head(h)
        s.box((155,215,1125,511),a,"#0b1722")
        s.text(640,267,"Cantor space has the property",29,a)
        s.box((332,324,948,479),b,"#23170d")
        s.text(640,371,"The chosen subspace can fail it" if mode==283 else "The chosen subspace fails it",30,b)
        s.text(640,431,detail,21)
        s.cap("Relative consistency, assuming ZFC is consistent." if mode==283 else "The coordinate sets are clopen in the subspace. The counterexample works in ZFC.",
              "Ambient theorem and obstruction: Boaz Tsaban. Project reconstruction for the book’s question.")
    return s.im

EPISODES={"m621":(m621,45),"m1414":(m1414,43),"P62":(p62,42),"P63":(p63,44),"m117":(m117,44),"m1593":(m1593,46),"m1585":(m1585,44),"m1591":(m1591,51)}
EPISODES.update({"m59":(isbell,48),"m60":(lambda t:isbell(t,True),48),"m141":(quotient,46),"m142":(lambda t:quotient(t,True),46)})
EPISODES.update({"m144":(finite_cores,44),"m167":(group_words,45),"m172":(rank_colors,44),"m1411":(group_transfer,43)})
EPISODES.update({"m116":(tail_phase,53),"m118":(cover_transfer,45),"m130":(rank_square,47),"m1056":(tile_shape,43)})
EPISODES.update({f"m{i}":(lambda t,i=i:coordinate_split(t,i),47) for i in range(281,285)})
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

