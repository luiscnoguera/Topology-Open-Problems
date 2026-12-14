#!/usr/bin/env python3
"""m129 explainer. Render locally using Pillow and FFmpeg, without external assets."""
import argparse
import math
import os
import subprocess
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, FPS = 1280, 720, 24
DUR = (5, 6, 8, 10, 7)
BG = "#0a111f"
PANEL = "#101c2f"
LINE = "#263851"
TEXT = "#eef4ff"
DIM = "#a5b7d2"
CYAN = "#80e5f2"
COLORS = ("#80e5f2", "#b3a1ff", "#fada91", "#fa9eaf")
SITES = ((-1, -1, "−−"), (1, -1, "+−"), (-1, 1, "−+"), (1, 1, "++"))

@lru_cache(None)
def font(size, kind="regular"):
    sans = {"regular": "DejaVuSans.ttf", "bold": "DejaVuSans-Bold.ttf",
            "mono": "DejaVuSansMono.ttf", "serif": "DejaVuSerif.ttf"}
    return ImageFont.truetype(str(Path(os.environ.get(
        "ANIMATION_FONT_DIR", "/usr/share/fonts/truetype/dejavu")) / sans[kind]), size)

def ease(x):
    x = max(0, min(1, x))
    return x*x*(3-2*x)

def frame(sec):
    n, t = 0, sec
    while n < len(DUR)-1 and t >= DUR[n]:
        t -= DUR[n]
        n += 1
    im = Image.new("RGB", (W,H), BG)
    d = ImageDraw.Draw(im)
    def label(x,y,s,z=26,c=TEXT,k="regular",a="la"):
        d.text((x,y),s,font=font(z,k),fill=c,anchor=a)
    def box(x0,y0,x1,y1,fill=PANEL,edge=LINE,rad=22):
        d.rounded_rectangle((x0,y0,x1,y1),rad,fill,edge,width=2)
    def dot(x,y,r,c):
        d.ellipse((x-r,y-r,x+r,y+r),fill=c)
    def line(a,b,fill=LINE,width=2):
        d.line((a,b),fill=fill,width=width)
    def arrow(a,b,c,w=3):
        line(a,b,c,w)
        ang = math.atan2(b[1]-a[1],b[0]-a[0])
        d.polygon([b,(b[0]-13*math.cos(ang-.45),b[1]-13*math.sin(ang-.45)),
                   (b[0]-13*math.cos(ang+.45),b[1]-13*math.sin(ang+.45))],fill=c)
    def header(k,title,sub):
        label(65,38,k,16,CYAN,"mono")
        label(62,69,title,47,TEXT,"serif")
        label(65,144,sub,22,DIM)
    def footer(s):
        label(65,610,s,22,TEXT)
        for i in range(5):
            d.rounded_rectangle((65+i*29,671,85+i*29,675),2,
                                fill=CYAN if i<=n else LINE)
        label(242,661,"OPEN PROBLEMS IN TOPOLOGY II   /   m129",15,DIM,"mono")
        label(1215,661,"LUIS NOGUERA  /  TOPOLOGY OPEN PROBLEMS",13,DIM,"mono","ra")
    def fibre(cx,cy,span, show=4, grid=True, cross=False):
        for i,(sx,sy,sg) in enumerate(SITES):
            x,y=cx+sx*span,cy-sy*span
            if i<show:
                if grid:
                    box(x-54,y-34,x+54,y+34,"#16243a",COLORS[i],14)
                    label(x,y+1,sg,25,COLORS[i],"mono","mm")
                else:
                    dot(x,y,7,COLORS[i])
            elif cross:
                box(x-54,y-34,x+54,y+34,"#1c2033",COLORS[i],14)
                label(x,y+1,sg,25,COLORS[i],"mono","mm")
    if n == 0:
        header("PREGUNTA 01   /   CAPÍTULO 06", "El cuadrado de la doble flecha",
               "¿Se puede cubrir con portadores de tres puntos y una red exterior numerable?")
        box(65,204,1215,560)
        label(113,264,"LA RESPUESTA",18,CYAN,"mono")
        label(112,312,"El mínimo es",45,TEXT,"serif")
        label(110,374,"exactamente cuatro.",48,TEXT,"serif")
        label(113,477,"La proyección da el 4. La topología descarta el 3.",20,DIM)
        centre=(981,383)
        for i,(sx,sy,sg) in enumerate(SITES):
            u=ease((t-.20-.42*i)/.8)
            if u>0:
                x,y=centre[0]+sx*(36+45*u),centre[1]-sy*(36+45*u)
                box(x-45,y-30,x+45,y+30,"#16243a",COLORS[i],13)
                label(x,y,sg,22,COLORS[i],"mono","mm")
        footer("m129 · Una respuesta afirmativa en ZFC para el rango exacto 4.")
    elif n == 1:
        header("PASO 01   /   PROYECCIÓN", "De uno a dos; de dos a cuatro",
               "La doble flecha D reemplaza cada etiqueta interior s por dos vecinos en el orden.")
        box(65,204,619,560); box(642,204,1215,560)
        label(95,235,"UNA COORDENADA",16,CYAN,"mono")
        label(672,235,"DOS COORDENADAS",16,CYAN,"mono")
        line((113,369),(571,369),"#4b678e",3)
        dot(343,369,6,TEXT); label(343,405,"s",24,TEXT,"serif","mm")
        dx=26+69*ease((t-.45)/1.1)
        for x,c,sg in ((343-dx,COLORS[0],"s⁻"),(343+dx,COLORS[1],"s⁺")):
            arrow((x,309),(343,355),c,2); dot(x,301,9,c)
            label(x,270,sg,29,c,"serif","mm")
        label(342,493,"Esquema de la proyección, no del espacio.",17,DIM,"regular","mm")
        fibre(929,388,58,show=min(4,max(0,int((t-1.1)*2.7))))
        label(929,507,"2 opciones por coordenada = 4 puntos",20,DIM,"regular","mm")
        footer("La proyección natural q: D² → [0,1]² da portadores de tamaño ≤ 4.")
    elif n == 2:
        header("PASO 02   /   CONVERGENCIA LATERAL", "Cuatro maneras de llegar",
               "En cada coordenada, llegar por debajo selecciona el signo −; por arriba, el signo +.")
        box(65,204,671,560); box(693,204,1215,560)
        label(92,234,"CUADRADO DE ETIQUETAS",16,CYAN,"mono")
        label(720,234,"FIBRA SOBRE (s,t)",16,CYAN,"mono")
        cx,cy=367,400
        d.rectangle((210,265,524,535),outline=LINE,width=2)
        line((210,cy),(524,cy),"#3c5271"); line((cx,265),(cx,535),"#3c5271")
        label(533,cy,"s",17,DIM,"serif"); label(cx,255,"t",17,DIM,"serif","mm")
        dot(cx,cy,8,TEXT)
        shown=0
        for i,(sx,sy,sg) in enumerate(SITES):
            p=t-.45-1.25*i
            if p<0:
                continue
            xx,yy=cx+sx*110,cy-sy*90
            arrow((xx,yy),(cx+sx*15,cy-sy*12),COLORS[i],2)
            u=ease(p/1.32)
            dot(cx+sx*(110-94*u),cy-sy*(90-76*u),7,COLORS[i])
            if p>=.85:
                shown=i+1
        fibre(958,393,61,show=shown)
        label(954,516,"Cada cuadrante recupera un punto distinto.",18,DIM,"regular","mm")
        footer("La etiqueta (s,t) es una sola. Sus cuatro límites en D² no lo son.")
    elif n == 3:
        header("PASO 03   /   COTA INFERIOR", "La red no puede separar la fibra",
               "Supón que existe una cubierta por portadores de ≤ 3 puntos con una red exterior numerable.")
        box(65,204,650,560); box(670,204,1215,560)
        label(92,233,"ELECCIÓN POR BAIRE",16,CYAN,"mono")
        # Schematic image of one closed network member; not a diagram of every boundary.
        box(105,279,603,518,"#14253a","#527491",15)
        d.rectangle((249,341,465,463),fill="#1a4257",outline="#80e5f2",width=2)
        for i,(sx,sy,sg) in enumerate(SITES):
            if t>=2.2+i*.40:
                arrow((357+sx*81,401-sy*45),(357+sx*13,401-sy*8),COLORS[i],2)
        dot(357,401,7,TEXT)
        label(356,312,"q(N) para un miembro cerrado N",18,TEXT,"regular","mm")
        label(356,492,"(s,t) fuera de todas las fronteras",17,DIM,"regular","mm")
        label(699,233,"LO QUE FUERZA LA RED",16,CYAN,"mono")
        rows = (
            ("01", "Si N toca la fibra, (s,t) es interior de q(N)."),
            ("02", "Los cuatro cuadrantes dan límites en N."),
            ("03", "Cerrado N contiene los cuatro puntos."),
            ("04", "Todo portador que toca la fibra los contiene."),
        )
        for i,(mark,s) in enumerate(rows):
            if t>=.35+[0,1.55,3.3,5.45][i]:
                yy=291+i*57
                label(701,yy,mark,16,COLORS[i],"mono")
                label(750,yy-2,s,18,TEXT)
        footer("Si un portador omitiera un punto, la red permitiría separarlo de ese punto.")
    else:
        header("RESULTADO   /   m129", "Cuatro es el mínimo",
               "La proyección da la cota superior. Las cuatro llegadas fuerzan la inferior.")
        box(65,204,1215,560)
        label(112,254,"PREGUNTA DEL LIBRO",18,CYAN,"mono")
        label(108,305,"Rango exacto de D²:  4",56,TEXT,"serif")
        line((113,398),(1165,398))
        label(113,432,"MISMA PRUEBA, MÁS COORDENADAS",16,CYAN,"mono")
        label(110,474,"Para Dʳ, hay 2ʳ llegadas independientes: rango exacto 2ʳ.",23,
              TEXT if t>=.9 else DIM)
        footer("Demostración y antecedentes acreditados en el repositorio.")
    return im

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-o", "--output", type=Path, default=Path("m129-doble-flecha.mp4"))
    parser.add_argument("--contact-sheet", type=Path, help="Also save representative frames for review.")
    args=parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    if args.contact_sheet:
        sheet=Image.new("RGB",(1280,1080),BG)
        for i,s in enumerate((2.5,9.0,17.9,27.4,33.0)):
            sheet.paste(frame(s).resize((640,360),Image.Resampling.LANCZOS),((i%2)*640,(i//2)*360))
        sheet.save(args.contact_sheet)
    cmd = ["ffmpeg","-hide_banner","-loglevel","error","-y",
           "-f","rawvideo","-pix_fmt","rgb24","-s",f"{W}x{H}",
           "-r",str(FPS),"-i","-","-c:v","libx264","-preset","fast","-crf","21",
           "-pix_fmt","yuv420p","-movflags","+faststart",
           "-metadata","title=m129 | El cuadrado de la doble flecha",
           "-metadata","artist=Luis Noguera | Topology Open Problems",str(args.output)]
    with subprocess.Popen(cmd,stdin=subprocess.PIPE) as proc:
        for i in range(sum(DUR)*FPS):
            proc.stdin.write(frame(i/FPS).tobytes())
        proc.stdin.close()
        if proc.wait():
            raise SystemExit("FFmpeg failed.")

if __name__ == "__main__":
    main()
