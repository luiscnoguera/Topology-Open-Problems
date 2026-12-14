#!/usr/bin/env python3
"""Full-width English cut of the m129 geometric proof."""
import argparse
import math
import subprocess
from pathlib import Path
from PIL import Image, ImageDraw
from render import font

W, H, FPS, DUR = 1280, 720, 24, 40
C = ("#4fe9ff", "#9ba1ff", "#ffc76d", "#ff73bd")
CASES = ((-1,-1,"−−"), (1,-1,"+−"), (-1,1,"−+"), (1,1,"++"))
WHITE, MUTED = "#ffffff", "#aeb6c5"
MINT, RED = "#a1f4bd", "#ff799c"
HEADS = ("Can three points suffice?", "Choose one label by Baire",
         "One label, four distinct limits", "The fourth point cannot be excluded",
         "The minimum is four")
CAPS = (
    (("Each interior coordinate splits in two. The natural fibers have at most four points.",),),
    (("Choose y off every boundary ∂q(N), with N a closed member of the outer network.",),
     ("If N meets the fiber over y, its projection contains a disk B around y.",)),
    (("Pick a sequence of labels in B from each quadrant, tending to y.",),
     ("Lift the labels to points of N. The quadrant determines their limit in D².",),
     ("N is closed, so all four limits belong to N.",)),
    (("Choose a carrier K meeting the fiber. With at most three points, K misses some x₄.",),
     ("The outer network supplies a closed N with K ⊆ N ⊆ D² ∖ {x₄}.",),
     ("But N meets the fiber, so it contains x₄. Contradiction.",)),
    (("The square has exact rank 4. In r coordinates, the same proof gives rank 2ʳ.",),),
)

def ease(x):
    x=max(0,min(1,x))
    return x*x*(3-2*x)

def frame(t):
    im=Image.new("RGB",(W,H),"#000000")
    d=ImageDraw.Draw(im)
    theta=.62+.105*math.sin(t/6)
    u,v=math.cos(theta),math.sin(theta)
    def P(x,y,z):
        return 641+161*(u*x+v*y), 435+161*(.335*(v*x-u*y)-z)
    def txt(x,y,s,k=27,c=WHITE,f="regular",a="mm"):
        d.text((x,y),s,fill=c,font=font(k,f),anchor=a)
    def line3(seq,c,w=2):
        d.line([P(*p) for p in seq],fill=c,width=w)
    def polygon(seq,c,outline=None):
        d.polygon([P(*p) for p in seq],fill=c,outline=outline,width=2)
    def circle(x,y,r,c=None,outline=None,w=2):
        d.ellipse((x-r,y-r,x+r,y+r),fill=c,outline=outline,width=w)
    def dot(p,r,c):
        circle(*P(*p),r,c)
    def arrow(a,b):
        p,q=P(*a),P(*b)
        colour="#657086"
        d.line((p,q),fill=colour,width=2)
        ang=math.atan2(q[1]-p[1],q[0]-p[0])
        d.polygon([q,(q[0]-16*math.cos(ang-.45),q[1]-16*math.sin(ang-.45)),
                     (q[0]-16*math.cos(ang+.45),q[1]-16*math.sin(ang+.45))],fill=colour)
    chapter=0 if t<6 else 1 if t<13 else 2 if t<26 else 3 if t<35 else 4
    txt(W/2,25,"m129    /    THE SQUARE OF THE DOUBLE ARROW",16,"#8eafc7","mono")
    txt(W/2,74,HEADS[chapter],43,WHITE,"serif")
    d.line((80,116,1200,116),fill="#202735",width=1)
    # The only Euclidean topology in the proof diagram is the base-label plane.
    corners=[(-2.1,-2.1,0),(2.1,-2.1,0),(2.1,2.1,0),(-2.1,2.1,0)]
    polygon(corners,"#060a11","#2d3c4c")
    for k in (-2,-1.5,-1,-.5,0,.5,1,1.5,2):
        line3([(k,-2.1,0),(k,2.1,0)],"#192331",1)
        line3([(-2.1,k,0),(2.1,k,0)],"#192331",1)
    if chapter:
        r=1.32*ease((t-6)/.8)
        polygon([(r*math.cos(j*math.tau/96),r*math.sin(j*math.tau/96),0)
                 for j in range(96)],"#0d2d39","#69b6cc")
        x,y=P(-.94,1.05,0)
        txt(x-12,y-17,"B ⊂ int q(N)",21,"#9fe4f6","mono","rm")
    arrow((-2.2,0,0),(2.47,0,0))
    arrow((0,-2.22,0),(0,2.47,0))
    arrow((0,0,0),(0,0,1.81))
    x,y=P(2.48,0,0);txt(x+19,y+3,"s",21,MUTED,"serif")
    x,y=P(0,2.48,0);txt(x+19,y-5,"t",21,MUTED,"serif")
    x,y=P(0,0,1.81);txt(x+18,y-1,"z",19,MUTED,"serif")
    dot((0,0,0),8,WHITE)
    x,y=P(0,0,0);txt(x-19,y+20,"y = (s,t)",22,WHITE,"mono","rm")

    for i,(sx,sy,pair) in enumerate(CASES):
        colour=C[i]
        z=.40+.40*i
        if chapter==0:
            a=ease((t-.25-.51*i)/1.1)
            if a:
                dot((0,0,max(.015,z*a)),9,colour)
                if a>.8:
                    x,y=P(0,0,z);txt(x+22,y,pair,22,colour,"mono","lm")
            continue
        age=t-13-2.25*i
        if t>=10:
            for j in range(8):
                if chapter==1 and j>int((t-10)*2.9):
                    continue
                a=.91*(.72**j)
                dot((sx*a,sy*a,0),5 if j<5 else 3,colour)
                h=age-.15*j
                if h<0:
                    continue
                z0=z*ease(h/.47)
                line3([(sx*a,sy*a,0),(sx*a,sy*a,z0)],"#384557",1)
                dot((sx*a,sy*a,z0),6 if j<5 else 3,colour)
        if age>=1.55:
            x,y=P(0,0,z)
            if chapter>=3:
                ring=MINT if i<3 or t>=30.8 else RED
                circle(x,y,17,None,ring,3)
            circle(x,y,9,colour)
            if i==3 and chapter>=3:
                txt(x-24,y-14,"x₄   ++",23,RED if t<30.8 else MINT,"mono","rm")
            else:
                txt(x+22,y-19 if i==3 else y+2,"x"+pair,22,colour,"mono","lm")

    if chapter==1:
        step=0 if t<9.4 else 1
    elif chapter==2:
        step=0 if t<16 else 1 if t<22.25 else 2
    elif chapter==3:
        step=0 if t<28.5 else 1 if t<30.8 else 2
    else:
        step=0
    caption=CAPS[chapter][step][0]
    d.rectangle((0,606,W,H),fill="#000000")
    d.line((125,610,1155,610),fill="#263142",width=1)
    txt(W/2,642,caption,22,MINT if (chapter,step)==(2,2) else RED if (chapter,step)==(3,2) else WHITE)
    txt(W/2,680,"Height z is only a visual label for the four signs.",15,MUTED)
    txt(68,681,f"0{chapter+1} / 05",14,"#8eafc7","mono","lm")
    txt(1212,681,"LUIS NOGUERA",14,"#8eafc7","mono","rm")
    d.rectangle((65,704,1215,706),fill="#273142")
    d.rectangle((65,704,65+1150*t/DUR,706),fill=C[0])
    return im

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("-o","--output",type=Path,default=Path("m129-double-arrow-3d-en.mp4"))
    p.add_argument("--contact-sheet",type=Path)
    args=p.parse_args()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    if args.contact_sheet:
        sheet=Image.new("RGB",(1280,1080),"black")
        for i,t in enumerate((4,11,23,27,33,37)):
            sheet.paste(frame(t).resize((640,360),Image.Resampling.LANCZOS),
                        (640*(i%2),360*(i//2)))
        sheet.save(args.contact_sheet)
    cmd=["ffmpeg","-v","error","-y","-f","rawvideo","-pix_fmt","rgb24","-s",f"{W}x{H}",
         "-r",str(FPS),"-i","-","-an","-c:v","libx264","-preset","fast","-crf","24",
         "-pix_fmt","yuv420p","-movflags","+faststart","-metadata",
         "title=m129 | The Square of the Double Arrow","-metadata","artist=Luis Noguera",str(args.output)]
    with subprocess.Popen(cmd,stdin=subprocess.PIPE) as proc:
        for i in range(DUR*FPS):
            proc.stdin.write(frame(i/FPS).tobytes())
        proc.stdin.close()
        if proc.wait():
            raise SystemExit("FFmpeg failed.")

if __name__=="__main__":
    main()
