from render_proof_series import Scene,COL,GREY,WHITE
import sys,subprocess
# Each row specifies the objects at successive steps, not just the conclusion.
D={}
raw="""m19|Bernstein integer fibers
Split only over B|real a;integer fiber Z;real b|Middle points of integer fibers are isolated; there are uncountably many.
Cover whole fibers|a outside B;real open interval;full preimage|Countably many intervals leave a closed subset of B, hence a countable remainder.
Separate two ways|rational cut;different integer levels;off-diagonal|Use rational cuts between different fibers and disjoint levels inside a fiber.
m21|Souslin branches off the diagonal
Start with a Souslin tree|node t;successors ordered as Z;clopen branch cylinder|Literature input: build the ordered branch space from the tree.
Keep minimal rectangles|first cylinder;minimal pair;second cylinder|Choose minimal admissible cylinder rectangles inside the given open cover.
Count intersections|countable predecessors;countable antichains;star-countable refinement|The rectangle refinement gives hereditary paracompactness. Existence is conditional.
m22|An irrational Scott domain
Double each endpoint|x minus;x plus;ordered carrier|Retain the upper copy so approximation distinguishes a lower-limit endpoint.
Filter by level|Gₙ open;closed interval inside Gₙ;small diameter|Choose level-dependent endpoints with strict containment and interpolation.
Recover the Scott topology|centered intervals;upper copy at irrational x;[x, b) trace|Directed shrinking recovers actual points; the upper copy retains the half-open boundary.
m23|A split ladder defeats countable order
Split selected branches|prefix s;ladder dδ;adjacent aδ and bδ|Successor cuts make prefix cylinders clopen in the modified ordered space.
Code compact sets|bounded digits;countably many cut bits;compact image|Compact traces use one countable ordinal bound; the bits give a metric Gδ copy.
Break a candidate base|smaller basic sets;both ladder endpoints;no local base|A chosen ladder remains in the nested basic sets with both endpoint copies.
m25|Weak perfection is hereditary
Pull back the open tests|closed C in Y;decreasing Vₙ;intersection in C|Restrict the ambient open tests from the closure of C in the larger space.
Pick disjoint carriers|maximal convex pieces;one point of C per piece;Gδ gluing|Glue singleton tests inside disjoint open carriers at each stage.
Repair missed intervals|left endpoint outside Vₙ;chosen point in C;right endpoint outside Vₙ|Add the selected points to the intersection; the repaired Gδ set is dense in C.
m26|Small diagonals through countable cuts
Split the pairs|x;convex open cover;y|A countable convex cover separates uncountably many selected off-diagonal pairs.
Choose ordered probes|left cofinal probe a;gap cut;right coinitial probe b|Interval packing bounds the probe families; one cut works for uncountably many pairs.
Transfer and metrize|coarser order topology;small diagonal;p-embedding|The cut separates those pairs in the order topology; classical results finish metrization.
m27|Branch representations by scalar coordinates
Encode a real suborder|point x;monotone q₀ and q₁;coordinate sequence|No coordinate range may contain an order copy of the original suborder.
Build the prefix tree|first coordinate;second coordinate;longer prefix|Tag nonempty fibers by length and order them by reverse inclusion.
Realize maximal branches|all finite prefixes;unique common point;lexicographic comparison|For uncountable A, finite realizability must give one point; countable A uses the scattered-order test.
m28|Countably many boundary exceptions
Mark the cylinder endpoints|open interior Iₜ;cylinder Cₜ;boundary exceptions|Each convex cylinder differs from its real interior by at most two endpoints.
Recognize surviving branches|two-sided limit point;maximal chain;unique branch point|Open membership tests recover a maximal chain after the countable exceptions are removed.
Build in the reverse direction|Gδ core;separate exceptions;countable tree|Use nested cells inside the open tests and treat exceptions separately.
m29|Countryman lines exclude Souslin sublines
Start with a Countryman line|stationary example;gamma covering property;Lindelöf|Todorčević supplies the existence and the covering property.
Look inside a product chain|first-coordinate fiber;nonempty open interval;next fiber|Uncountable fibers force pairwise disjoint open intervals along the order.
Apply countable cellularity|countably many exceptional fibers;countably many chains;contradiction|Outside all exceptions every fiber is countable, so a CCC suborder cannot be uncountable.
m30|An interior-cone Souslin subtree
Retain nodes with interior|tree node t;convex upper cone;nonempty interior|The retained set is downward closed.
Hit every level|ancestor at alpha;middle point;descendant at alpha+2|The open interval between the outer points proves the first cone has interior.
Exclude uncountable antichains|incomparable cones;disjoint open interiors;countable antichain|The CCC rules out uncountable antichains and the inherited tree is Souslin."""
for block in raw.splitlines():
    parts=block.split('|')
    if len(parts)==2:
        i,topic=parts;D[i]=(topic,[])
    else:
        title,objs,cap=parts;D[i][1].append((title,objs.split(';'),cap))
def draw(i,t):
 topic,stages=D[i]; k=min(2,int(t/5)); phase=t-5*k
 title,pts,cap=stages[k]; s=Scene(i,topic.upper(),t,15);s.head(title)
 xs=[238,640,1042]; y=358
 if i in ['m19','m22','m25','m26','m28','m29']:
  s.line((110,y),(1170,y),GREY,2)
  for x in range(130,1170,35):s.line((x,y-4),(x,y+4),GREY,1)
 if i in ['m21','m24','m27','m28','m30'] and k!=2:
  for j in range(3):
   x=xs[j]
   s.line((x,339),(x-69,238),COL[j],3);s.line((x,339),(x+69,238),COL[j],3)
   s.dot(x-69,238,13,COL[j]);s.dot(x+69,238,13,COL[j])
 if i in ['m19','m22','m25','m26','m29'] and k==1:
  for j in range(3):
   x=xs[j];s.box((x-115,242,x+115,383),COL[j])
 if i=='m17' and k==1:
  for a in range(3):
   s.box((435+50*a,170+30*a,670+50*a,275+30*a),COL[a])
 elif i=='m18':
  s.box((159,295,1120,424),COL[2])
 elif i=='m1606':
  for a in range(3):
   for b in range(3):
    s.box((480+a*100,166+b*44,576+a*100,206+b*44),COL[a] if a==b else GREY)
 for j,(x,label) in enumerate(zip(xs,pts)):
  if phase<.32*j:continue
  if j and i not in ['m17','m18']:s.arrow((xs[j-1]+38,y),(x-35,y),GREY)
  s.dot(x,y,25 if i!='m17' or j!=1 else 38,COL[j]);s.text(x,447,label,23,COL[j])
 s.cap(cap); return s.im
if __name__=='__main__':
 i=sys.argv[1]; p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r','12','-i','-','-an','-c:v','libx264','-preset','ultrafast','-crf','27','-threads','2','-pix_fmt','yuv420p','out/'+i+'-visual-proof.mp4'],stdin=subprocess.PIPE)
 for n in range(180): p.stdin.write(draw(i,n/12).tobytes())
 p.stdin.close();sys.exit(p.wait())
