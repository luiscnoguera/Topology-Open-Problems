# Geometric support compression: smooth fans and coherent finite quotients
Luis Noguera — 2026-12-14. Written proof, not Lean-certified, no priority claim. Continuation of ARITY-COMPRESSION.md and CATEGORY-CODES.md; branch tip checked at 7788133341c6c729a9e5a672819c31f801a7e321. No changes to main or registry.

## 1. Exact scope and attribution

Chapter 35, Problems 31–39, public draft printed pp.330–331 (PDF page indices 339–340), verified visually: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf .
P34 / m727 asks for a dendroid with a mean and without a hyperspace retraction. P32 / m724 asks for a hyperspace retraction under Kelley, and P36 / m729 asks for a mean under Kelley. P35 / m728 concerns uniform arcwise connectedness given a mean. These are not questions restricted to fans.
W. J. Charatonik's classical representation theorem says smooth fans embed in the Cantor fan (Images of the Cantor fan, 1989, https://www.sciencedirect.com/science/article/pii/S0166864189800057). Smooth fans are therefore planar; the general planar arc-smooth retraction result was established by J. J. Charatonik, W. J. Charatonik, K. Omiljanowski and J. R. Prajs, On plane arc-smooth structures (1998), https://scholarsmine.mst.edu/math_stat_facwork/73/. The existence of a hyperspace retraction for smooth fans is consequently not a new claim. Our contribution in this note is the explicit two-witness formula, compatible nonexpansive metric and finite quotient reconstruction; no priority is asserted for these either.

## 2. A single operation, arbitrary arity, two witnesses

Write the Cantor fan as the cone on the ordered Cantor set C⊂[0,1], collapsing C×{0} to o. A subcontinuum containing o and having all its radial segments is represented by a closed downward-closed set
    D = {(c,t): c∈C, 0≤t≤h(c)}
with h:C→[0,1] upper semicontinuous (allow h=0). An embedded smooth fan has this form: the unique arc from its vertex to a point is contained in the subcontinuum. Its vertex maps to the cone vertex because it is a ramification point; arcs and singleton may also be represented in this class. Closedness of D follows by taking the inverse image under the cone quotient. No continuity of h is needed.

For positive heights put
    (c,t) ∧ (d,s) = (min(c,d), min(t,s)),
and make o absorbing. The output is valid: whichever argument supplies the smaller direction has height at least min(t,s). Commutativity, associativity and idempotence follow from coordinate minima and absorption. On the positive-height part both coordinates are continuous; at an input tending to o the output height tends to zero, hence the output tends to o. Thus it is a continuous mean.

For a finite nonempty set A with no o, the fold is exactly
    R(A) = (min c(A), min t(A)).
Two members suffice to determine both minima. If o∈A, one member suffices. The same formula works for any nonempty compact A: if it does not contain o its height minimum is positive, so its direction set is compact and has a minimum attained in A; the output lies in the same radial segment as a minimizing direction. If o∈A, set R(A)=o. Therefore every compact A has an actual support of size ≤2. No arbitrary choice of binary iteration or ordering of an enumeration is required. R({x})=x. The bound is sharp for this operation if two distinct directions have positive height: select the point on the smaller direction at a larger height and the point on the larger direction at a smaller height, both possible by radial downward closure. Their meet is neither input.

## 3. Constructing a metric with no propagation loss

Use the usual lexicographic order on C≈{0,1}^N. For every finite depth n, the 2^n prefix cylinders are ordered and clopen. Each nontrivial final segment U of this finite ordered partition is clopen and upward closed. Define
    f_0(c,t)=t,
    f_U(c,t)=t · 1_U(c),
    f_0(o)=f_U(o)=0.
All these maps are continuous: above zero direction is continuous and the indicators are clopen; at o they are bounded by height. They preserve meet as real minimum because 1_U(min(c,d))=min(1_U(c),1_U(d)). They separate points: f_0 separates heights and some finite-depth cut separates unequal directions at the same positive height.

Define
    d*(x,y) = max( |f_0(x)-f_0(y)|,
                  sup_{n≥1,U at depth n} 2^(-n)|f_U(x)-f_U(y)| ).
This is a metric (supremum of weighted pseudometrics, with separation), compatible with the original compact topology: finitely many low-depth coordinates are continuous and the tail is uniformly ≤2^(-n), so the identity into d* is continuous, then compactness gives a homeomorphism. For real minima, |min(a,b)-min(c,d)|≤max(|a-c|,|b-d|). Applying this coordinatewise yields
    d*(x∧y,z∧w) ≤ max(d*(x,z),d*(y,w)).
More directly, f_U(R(A))=min_{a∈A}f_U(a) for each U, also when A contains o. A real-valued 1-Lipschitz function has its minimum on a compact set 1-Lipschitz in Hausdorff distance. Taking weighted suprema gives
    d*(R(A),R(B)) ≤ H_{d*}(A,B).
Thus R is nonexpansive, and it has optimal Lipschitz constant 1 on nondegenerate X because it fixes singletons. This proves continuity without separately considering moving supports.

For arbitrary compact metrizable meet semilattices with a countable point-separating family of continuous interval-valued meet homomorphisms, exactly the same weighted supremum metric yields nonexpansiveness and a hyperspace retraction (coordinatewise minima on compact sets belong to the closed embedded image, by approximation by finite sets). This is the standard Lawson separation viewpoint, not a novel characterization. See Banakh–Bardyla–Gutik, https://doi.org/10.1007/s00233-021-10184-z. The useful fan-specific fact is that the homomorphisms are explicitly constructed from finite prefix cuts.

## 4. Genuine finite quotient geometry, rather than merely rounding labels

At depth n let P_n be the finite ordered set of prefix cylinders of C and H_I=max_{c∈I}h(c). Maxima exist by upper semicontinuity on a compact cylinder. Take the finite fan T_n with one segment [0,H_I] for every I, glued at zero; zero-length branches are ignored as positive branches. Send (c,t) to (I_n(c),t), and o to o. The map q_n:X→T_n is continuous and surjective. For a finer prefix J⊂I, the bonding map p_n^{n+1} sends (J,t) to (I,t) and o to o. It is defined since H_J≤H_I. It is onto since H_I is the maximum of its child lengths. These maps are meet homomorphisms because the prefix map is nondecreasing in lexicographic order and height is unchanged. Give each T_n the truncated metric defined by the height and all cuts of depths ≤n (coarse cuts are unions of fine branches). Then all q_n and bonding maps are nonexpansive.

The canonical map X→lim T_n is a homeomorphism. It is injective by separation of directions by prefixes and preservation of height. For surjectivity, a compatible thread has a common height t. If t=0 it is the vertex. Otherwise its nested cylinders have a unique common c and H_{I_n}≥t. Pick c_n∈I_n with h(c_n)≥t. Then c_n→c; upper semicontinuity gives h(c)≥t. So (c,t) realizes the thread. Continuity and compact-to-Hausdorff give the homeomorphism.
Define R_n on K(T_n) by the same minimum-direction and minimum-height rule, with vertex absorption. For compact A,
    p_n^{n+1}(R_{n+1}(A)) = R_n(p_n^{n+1}[A]),
by the two coordinate minima (including zero). Therefore compatible outputs are recovered without diagonal selection, a common-modulus search, or a Hausdorff-limit extraction of graphs:
    q_n(R(A)) = R_n(q_n[A]).
If two points agree under q_n, their metric d* is at most 2^(-n-1), since all cuts through depth n agree. More generally
    d*(x,y) ≤ max(d_n(q_n x,q_n y),2^(-n-1)).
At precision epsilon it suffices to select n with 2^(-n-1)≤epsilon. The retraction on the quotient uses at most two minimizing input points, independent of depth and cardinality. This is an information bound, not a complexity bound on locating a minimizing point in an arbitrary compact set or computing H_I. The quotients are finite fans (finite branch labels plus continuous height), not finite discrete spaces.

## 5. An obstruction to the natural rooted meet

On the Cantor fan, the alternative operation m_root(x,y), the last common point of the two rooted arcs, is not continuous. Take distinct directions c_j→c and fixed height t>0 in the full Cantor fan. For x_j=(c_j,t), x=(c,t), m_root(x_j,x)=o but m_root(x,x)=x. So the purely combinatorial rooted intersection can have breadth two and still fail continuity. The lexicographic direction is additional topology-compatible data, not a cosmetic replacement of the rooted meet. The formula in §2 instead converges to x. This identifies the precise geometric defect (branch collision at nonzero height) in the attempt to use the usual rooted meet on all dendroids.

## 6. Transfer rule and scope

A compact metrizable retract X of a countable product of compacta Y_i admitting hyperspace retractions R_i also admits one: if e:X→Y=∏Y_i is an embedding with retraction r:Y→X, set
    R_X(A)=r((R_i(pr_i[e[A]]))_i).
Each coordinate is continuous by continuity of induced compact-set maps, and singletons are fixed. In particular this works for retracts of products of smooth fans, whether or not an associative mean survives the retraction. It is an elementary transfer, not a claim that all smooth dendroids are such retracts; indeed smooth dendroids without means are known.

The general m727 remains open within this work. A counterexample cannot be a smooth fan, nor a retract of a product of the above factors. For fans with Kelley the classical implication Kelley→smooth (https://www.jstor.org/stable/2047254) makes the construction apply to the fan cases of m724 and m729. The fan restriction cannot be silently removed. The smooth-fan case of m728 follows from classical smoothness implying uniform arcwise connectedness; no solution for arbitrary means is asserted. No new marginal has been registered. No Lean run was performed.

Next test: find compatible finite quotient operations on a genuinely branched nonfan dendroid (not merely individual means on each finite tree). Arbitrary bonding maps need not preserve the chosen minima; continuity of each finite mean separately does not supply compatibility or a common modulus. A failure of this chosen representation is not itself a counterexample to m727.
