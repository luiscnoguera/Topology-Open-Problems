from render_proof_series import Scene,COL,GREY,WHITE,GRID,W,H,FPS,EPISODES,main,ease
import math
D={
633:("Kelley in an inverse limit", ("Test at finite stages","Take compatible limits","Control the product tail"),("At each sufficiently late stage find a nearby continuum through the marked point.","Along cofinal stages, compactness gives compatible projected continua.","A late coordinate controls the finite prefix; the weighted tail is small."),("a, b","Hₘ / Lₘ","Kelley")),
634:("Kelley for permutation maps",("Count grid vertices","Lift the short interval","Recover the continuum"),("Grid counts cannot increase along projections toward later stages; they stabilize.","A short interval without interior grid values lifts before any turning value.","Take compatible limits of the lifted intervals to obtain Kelley witnesses."),("G ∩ Hₘ","short lift","Kelley")),
635:("Why the inverse limit cannot be a disk",("Interior levels separate","Delete the fixed prefix","Disjoint open disks"),("An interior coordinate level separates the disk and contains a nontrivial continuum.","At its first varying coordinate, stationarity identifies a fibre slice with a strip.","Each fibre then contains an open disk, contradicting second countability."),("fixed prefix","varying coordinate","contradiction")),
637:("Choosing a conjugacy",("Organize rational PL approximations","Prune and follow a branch","A skew tent forces a cusp"),("Keep finite strings with small commutation residuals and summable successive distances.","Transfinite pruning and a surviving branch give a conjugacy. This is not an algorithm.","For skew apex a > 1/2, h(2⁻ᵏ)=aᵏ. The slopes diverge, also at interior dyadics."),("mesh residual","surviving branch","(2a)ᵏ → ∞")),
1567:("Products of Cₖ-stratifiable spaces",("Recover Polish factors","Weight the coordinate metrics","Recover Cₖ-stratifiability"),("Use Reznichenko’s equivalence for separable metrizable spaces.","Truncate each complete metric at 1; weight coordinate n by 2⁻ⁿ⁻¹.","Coordinate convergence and the summable tail give a complete product metric."),("Polish factors","Σ weighted dₙ","Polish product")),
1583:("When compact lifts force biquotience",("Lift the sequence neighborhood","Remove a closed remainder","Recover the neighborhood"),("Lift a sequence set C around y to a compact set K.","Finitely many opens cover K at the fibre; remove the closed image of the remainder.","Conversely use the disjoint sum of sequence sets and interleave finitely many sequences."),("K → C","C minus f[K ∖ W]","neighborhood of y")),
1590:("A vertical interval recovers a network",("Avoid all trace boundaries","Keep a closed rational interval","Recover a compact carrier"),("On each vertical line only countably many closed trace types occur.","At a generic t, each trace containing t contains a rational closed interval J.","Intersect the recovered closed sets and use finite cuts to build the outer network."),("t","J","Cₓ")),
1597:("A planar source with nonperiodic index",("Double angle and radius","Compare boundary loops","Count the winding"),("Use f(reⁱᶿ) = 2r e²ⁱᶿ. Every nonzero orbit escapes.","On a circle the displacement is homotopic through nonzero loops to fⁿ.","The degree is 2ⁿ, so the fixed point index sequence is not periodic."),("r → 2r","θ → 2θ","index = 2ⁿ")),
1603:("Same homotopy types, different limits",("Attach one thin arc","Choose the continuum in the limit","Degree obstructs movability"),("Visit a finite net with an elevated arc attached once to Aₙ; its height tends to zero.","The arc preserves the homotopy type; the approximants converge to M × C.","A point gives a movable limit. The dyadic solenoid forces 2ʲ = 2ʲ⁺¹d, impossible."),("Aₙ","M × C","point / solenoid")),
1605:("A maximal compatible topology need not be discrete",("Parity misses the product topology","Take upper bounds of chains","Maximal, yet nondiscrete"),("The basis eₙ converges to zero, while parity takes value −1 on every eₙ.","A basic neighborhood uses finitely many opens and comes from one chain member.","Zorn gives a maximal topology keeping the same characters. Parity remains discontinuous."),("eₙ → 0","open kernel","Zorn"))
}
def diagram(s,i,j,u):
    c=COL[j]; Y=370
    if i==1597:
        for k,r in enumerate((78,135,176)):
            s.d.ellipse((640-r,Y-r,640+r,Y+r),outline=COL[k],width=3)
            a=(1 if k==0 else 2**j)*u*6.283
            s.dot(640+r*math.cos(a),Y+r*math.sin(a),10,COL[k])
    elif i in (1583,1590,635):
        for k in range(5):
            x=280+k*180
            s.line((x,240),(x,505),GRID,3)
            if i==1590:
                s.line((x,315+k*12),(x,450+k*7),COL[k],8)
                s.dot(x,390,10,WHITE)
            elif i==635:
                s.d.ellipse((x-50,300,x+50,440),outline=COL[k] if j else GRID,width=4)
                s.line((x,307),(x,437),COL[k],5)
            else:
                s.arrow((x,290),(640+(x-640)*.46,450),COL[k]);s.dot(x,290,12,COL[k])
        if i==1590:s.line((240,390),(1040,390),WHITE,2)
    elif i==1603:
        centers=[(335,427),(480,330),(650,420),(775,304),(930,387)]
        for k,(x,y) in enumerate(centers):
            s.dot(x,y,12,GREY)
            if k:
                a,b=centers[k-1];z=ease((u-k*.10)*2)
                s.line((a,b),(a+(x-a)*z,b+(y-b)*z),COL[0],5)
        r=80
        s.d.ellipse((335-r,427-r,335+r,427+r),outline=COL[2],width=5)
    elif i==1567 or i==1605:
        for k in range(9):
            x=250+k*98
            s.box((x-40,305,x+40,442),COL[k%5] if k<=int(u*10) else GRID)
            s.text(x,370,str(int(k==int(u*8))) if i==1605 else ("d"+str(k)),26)
        s.arrow((260,477),(1030,477),c)
    elif i==637 and j==2:
        for k in range(2):
            x=300+k*430;a=.5 if k==0 else .72
            s.line((x,490),(x+280*a,267),COL[k],5)
            s.line((x+280*a,267),(x+280,490),COL[k],5)
    else:
        for k in range(4):
            y=255+72*k
            s.line((240,y),(1040,y),GRID,3)
            a=340+56*k;b=900-40*k
            s.line((a,y),(b,y),COL[k],6)
            s.dot(a+(b-a)*ease(u),y,10,WHITE)
            if k:s.arrow((1030,y),(1030,y-60),GREY)
            if i==634:
                for l in range(7):s.dot(240+l*133,y,5,GREY)
    s.text(640,553,D[i][3][j],29,c,"m")
def render(i,t):
    title,heads,caps,_=D[i];j=min(2,int(t/8));s=Scene("m"+str(i),title.upper(),t,24)
    s.head(heads[j]);diagram(s,i,j,(t-j*8)/8);s.cap(caps[j]);return s.im
EPISODES.update({"m"+str(i):(lambda t,i=i:render(i,t),24) for i in D})
if __name__=="__main__":main()
