#!/usr/bin/env python3
"""Render the m129 proof as a three-dimensional coordinate diagram."""
import argparse
import math
import subprocess
from pathlib import Path

from PIL import Image, ImageDraw

from render import font

W, H, FPS, DURATION = 1280, 720, 24, 39
PALETTE = ("#4ae4ff", "#7589ff", "#ffba63", "#f877be")
CASES = ((-1,-1,"−−"), (1,-1,"+−"), (-1,1,"−+"), (1,1,"++"))
WHITE = "#f3f6fb"
MUTED = "#a8b1c3"
GRID = "#262d3a"
AXIS = "#586276"

def ease(x):
    x = min(1,max(0,x))
    return x*x*(3-2*x)

def frame(t):
    im = Image.new("RGB",(W,H),"#000000")
    d = ImageDraw.Draw(im)
    angle=.54 + .085*math.sin(t/5.5)
    cx, cy, s = 430, 492, 110
    def project(x,y,z):
        a,b=math.cos(angle), math.sin(angle)
        return (cx+s*(a*x+b*y),cy+s*(.43*(b*x-a*y)-z))
    def text(x,y,label,size=22,c=WHITE,k="regular",a="la"):
        d.text((x,y),label,fill=c,font=font(size,k),anchor=a)
    def path3(seq,c,w=2):
        d.line([project(*p) for p in seq],fill=c,width=w)
    def shape(seq,fill,outline=None):
        d.polygon([project(*p) for p in seq],fill=fill,outline=outline,width=2)
    def point(x,y,r,c,outline=None):
        d.ellipse((x-r,y-r,x+r,y+r),fill=c,outline=outline,width=2)
    def dot(p,r,c):
        point(*project(*p),r,c)
    def arrow(a,b,c=AXIS):
        p,q=project(*a),project(*b)
        d.line((p,q),fill=c,width=2)
        theta=math.atan2(q[1]-p[1],q[0]-p[0])
        d.polygon([q,(q[0]-12*math.cos(theta-.475),q[1]-12*math.sin(theta-.475)),
                     (q[0]-12*math.cos(theta+.475),q[1]-12*math.sin(theta+.475))],fill=c)
    def lines(y,seq,c=WHITE):
        for i,item in enumerate(seq):
            text(880,y+31*i,item,21,c)

    stage=0 if t<6 else 1 if t<13 else 2 if t<26 else 3 if t<35 else 4
    names=("La proyección","Una etiqueta interior","Cuatro llegadas distintas","El cuarto punto no se puede excluir","Rango exacto: 4")
    text(64,34,"OPEN PROBLEMS IN TOPOLOGY II   /   CAP. 6 · m129",15,"#95a4bc","mono")
    text(61,64,"El cuadrado de la doble flecha",47,WHITE,"serif")
    d.line((65,142,1215,142),fill=GRID,width=2)
    d.line((850,189,850,592),fill=GRID,width=2)

    # Euclidean geometry is used for the label plane only. Heights are tags.
    shape([(-2.25,-2.25,0),(2.25,-2.25,0),(2.25,2.25,0),(-2.25,2.25,0)],"#090e17","#31394b")
    for k in range(-2,3):
        path3([(k,-2.25,0),(k,2.25,0)],GRID,1)
        path3([(-2.25,k,0),(2.25,k,0)],GRID,1)
    if t>=6:
        r=1.28*ease((t-6)/1.1)
        ring=[(r*math.cos(i*math.tau/80),r*math.sin(i*math.tau/80),0) for i in range(80)]
        shape(ring,"#112c37","#64a7b5")
        x,y=project(-.9,.8,0)
        text(x-19,y-24,"B ⊂ int q(N)",16,"#a1d8e0","mono","ra")
    arrow((-2.51,0,0),(2.70,0,0))
    arrow((0,-2.52,0),(0,2.70,0))
    arrow((0,0,0),(0,0,2.85))
    for p,name,dx,dy in (((2.7,0,0),"s",18,3),((0,2.7,0),"t",18,-4),((0,0,2.85),"z",12,-15)):
        x,y=project(*p);text(x+dx,y+dy,name,20,MUTED,"serif")
    dot((0,0,0),7,WHITE)
    x,y=project(0,0,0);text(x-14,y+13,"y = (s,t)",19,WHITE,"mono","ra")
    if t>=6.2:
        x0,y0=project(-2,-1.9,0)
        text(78,578,"plano de etiquetas",15,MUTED,"mono")

    for i,(sx,sy,sign) in enumerate(CASES):
        colour=PALETTE[i]
        z=.63+.59*i
        if t<6:
            # Unfold the 2 x 2 labels; the same base projection is drawn in every case.
            u=ease((t-.25-.45*i)/.9)
            if u:
                dot((0,0,max(.05,z*u)),8,colour)
        else:
            if t>=13:
                age=t-13-2.20*i
                if age>=0:
                    # Discrete points of one sequence in N, not paths in D².
                    for j in range(8):
                        h=age-.17*j
                        if h<0:
                            continue
                        a=.87*(.71**j)
                        p=(sx*a,sy*a,0)
                        dot(p,4 if j<5 else 3,colour)
                        q=(sx*a,sy*a,z)
                        u=ease((h-.08)/.5)
                        if u:
                            path3([p,(q[0],q[1],z*u)],"#364252",1)
                            dot((q[0],q[1],z*u),5 if j<5 else 3,colour)
                    if age>=1.55:
                        dot((0,0,z),8,colour)
            elif t>=9.5:
                for j in range(4):
                    a=.86*(.67**j)
                    dot((sx*a,sy*a,0),3,colour)
        show=t<6 and t>.85+.45*i or t>=14.55+2.20*i
        if show:
            x,y=project(0,0,z)
            if t>=26 and i<3:
                point(x,y,14,None,"#a8efae")
            if t>=26 and i==3:
                rr=15+4*math.sin(7*t) if t<30 else 17
                point(x,y,rr,None,"#ff7b8d" if t<30 else "#a8efae")
            if i==3 and t>=26:
                text(x-24,y,"x₄  ++",17,colour,"mono","rm")
            else:
                text(x+22,y-12 if i==3 else y+1,"x"+sign,17,colour,"mono","lm")
    if stage==0:
        lines(322,["Cada etiqueta interior tiene","dos vecinos en cada eje.","En el cuadrado: 2 × 2 = 4."])
        lines(460,["La proyección da la cota 4.","¿Bastan portadores de tres?"],MUTED)
    elif stage==1:
        lines(322,["Baire: elegimos y fuera de","todas las fronteras ∂q(N)."])
        lines(418,["Si N toca la fibra sobre y,","q(N) contiene un disco B","alrededor de y."],MUTED)
    elif stage==2:
        lines(322,["De cada cuadrante, tomamos","etiquetas de B que tienden a y."])
        lines(418,["Elevamos cada etiqueta a un","punto de N. El lado de llegada","decide su límite en D²."],MUTED)
        if t>22:
            text(880,541,"N es cerrado: contiene los 4.",19,"#a8efae","bold")
    elif stage==3:
        lines(314,["Sea K un portador con ≤ 3","puntos que toca la fibra."])
        lines(404,["x₄ queda fuera de K.","La red pide K ⊆ N ⊆ D² ∖ {x₄}."],MUTED)
        if t>=30:
            text(880,521,"Pero N contiene x₄.",21,"#ff9cab","bold")
            text(880,554,"Contradicción.",20,WHITE,"bold")
    else:
        lines(330,["D² pertenece a LΣ(≤ 4),","pero no a LΣ(≤ 3)."])
        lines(427,["En r coordenadas, la misma","prueba da rango exacto 2ʳ."],MUTED)
    text(880,200,f"0{stage+1}  /  LA DEMOSTRACIÓN",14,"#94afcb","mono")
    # Keep the longer step title in two well-spaced lines.
    if stage==3:
        text(879,234,"El cuarto punto",28,WHITE,"serif")
        text(879,269,"no se puede excluir",28,WHITE,"serif")
    else:
        text(878,242,names[stage],27,WHITE,"serif")
    d.line((65,630,1215,630),fill=GRID,width=2)
    text(65,653,"z separa los signos en el dibujo; no es una coordenada topológica de D².",16,MUTED)
    text(1215,653,"LUIS NOGUERA · m129",14,MUTED,"mono","ra")
    d.rectangle((65,692,1215,694),fill="#252a36")
    d.rectangle((65,692,65+1150*t/DURATION,694),fill="#80e5f2")
    return im

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("-o","--output",default="m129-doble-flecha-3d.mp4",type=Path)
    p.add_argument("--contact-sheet",type=Path)
    a=p.parse_args()
    a.output.parent.mkdir(parents=True,exist_ok=True)
    if a.contact_sheet:
        sheet=Image.new("RGB",(1280,1080),"black")
        for i,t in enumerate((4,10,23,28,32,37)):
            sheet.paste(frame(t).resize((640,360),Image.Resampling.LANCZOS),
                        (640*(i%2),360*(i//2)))
        sheet.save(a.contact_sheet)
    cmd=["ffmpeg","-v","error","-y","-f","rawvideo","-pix_fmt","rgb24","-s",f"{W}x{H}",
         "-r",str(FPS),"-i","-","-an","-c:v","libx264","-preset","fast","-crf","22",
         "-pix_fmt","yuv420p","-movflags","+faststart","-metadata",
         "title=m129 | Demostración geométrica en 3D","-metadata","artist=Luis Noguera",str(a.output)]
    with subprocess.Popen(cmd,stdin=subprocess.PIPE) as proc:
        for i in range(DURATION*FPS):
            proc.stdin.write(frame(i/FPS).tobytes())
        proc.stdin.close()
        if proc.wait():
            raise SystemExit("FFmpeg failed.")

if __name__=="__main__":
    main()
