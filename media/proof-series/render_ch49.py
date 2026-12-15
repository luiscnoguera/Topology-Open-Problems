import sys, subprocess
from pathlib import Path
from render_proof_series import Scene,COL,GREY
def draw(i,t):
 s=Scene(i,"COMPUTATIONAL TOPOLOGY",t,16)
 k=min(3,int(t/4))
 if i.endswith("5.5"):
  s.head(["Two intervals, one sampled cloud","Split where the gap exceeds 2d","A sound perturbation closes the gap","An exact stability radius"][k])
  r=0 if k<2 else min((t-8)/3,1)/40
  x=lambda z:190+360*z
  p=[j/4+r for j in range(5)]+[1.5+j/4-r for j in range(5)]
  for a,b in [(0,1),(1.5,2.5)]:s.line((x(a),255),(x(b),255),COL[0],14)
  s.text(640,210,"Truth: two components",28,COL[0])
  for a in p:s.dot(x(a),350,8,COL[1])
  gap=p[5]-p[4];d=.2+r
  s.line((x(p[4]),375),(x(p[5]),375),COL[2],4)
  s.text(640,407,f"Cross gap {gap:.3f}     |     split threshold 2d = {2*d:.3f}",25)
  for a,b in ([(p[0],p[4]),(p[5],p[-1])] if gap>2*d+1e-10 else [(p[0],p[-1])]):s.line((x(a),472),(x(b),472),COL[3] if gap>2*d+1e-10 else COL[4],12)
  s.cap(["Samples are a sound observation of the two-interval truth.","At every joint displacement r < 1/40, both hulls stay distinct.",
    "Move the samples inward and increase d by the same amount.","At r = 1/40, equality prevents a split. The merged hull has the wrong type."][k],
    ["d = ε = 1/5 at the nominal input.","The affine maps back to the true intervals meet the perturbed tolerance.",
    "The altered cloud remains within the declared error of the truth.","This is the exact open-ball stability radius for the fixed truth and sound inputs."][k])
 else:
  s.head(["One observation, multiple prototypes","Test the same output against all candidates","Different types obstruct recovery","Fidelity is not persistence"][k])
  for j in range(3):s.dot(500+j*135,201,9,COL[0])
  s.text(640,167,"Observed data d",27,COL[0])
  for x in (370,910):s.arrow((640,227),(x,302),COL[2])
  for j,(x,label) in enumerate([(370,"Compatible prototype M₁"),(910,"Compatible prototype M₂")]):
   s.text(x,329,label,26,COL[j])
   if j==0:s.line((x-130,390),(x+130,390),COL[j],12)
   else:
    s.line((x-130,390),(x-29,390),COL[j],12);s.line((x+29,390),(x+130,390),COL[j],12)
  if k:s.text(640,480,["","Require Rε(V,M) for every M in C(d)","No single V has both component counts","Compare Vη₁ and Vη₂ directly at tolerance ε"][k],32)
  s.cap(["An abstract observation fiber may contain different topological types.",
   "A data-only rule returns one V; it cannot choose the hidden truth.",
   "A shape comparison still requires a categorical isomorphism.",
   "The full-tail persistence requirement is separate from pointwise fidelity."][k],
   ["Schematic observation fiber; the horizontal lines represent intervals.","Use the original directed shape relation, not a substitute metric.",
   "Do not confuse a nonempty set of possible types with successful reconstruction.",
   "This reformulates the criterion; it is not a universal reconstruction algorithm."][k])
 return s.im
if __name__=="__main__":
 i=sys.argv[1];Path("out").mkdir(exist_ok=True)
 p=subprocess.Popen(["ffmpeg","-y","-loglevel","error","-f","rawvideo","-pix_fmt","rgb24","-s","1280x720","-r","10","-i","-","-c:v","libx264","-preset","ultrafast","-crf","30","-threads","1","-pix_fmt","yuv420p",f"out/{i}-visual-proof.mp4"],stdin=subprocess.PIPE)
 for n in range(160):p.stdin.write(draw(i,n/10).tobytes())
 p.stdin.close();sys.exit(p.wait())
