# Matched-anchor gluing in physical coordinates (P1144)

**Status:** partial. Starting point: commit c732006a890f46e73adef6dc880e79d049470b56. The problem is Filippov's [Problem 4, pp. 559–562](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=572). We use the codimension-zero relative extension consequence of [Edwards–Kirby, Theorem 5.1](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/edwakirb.pdf#page=9), as stated and derived in [the cocycle note](P1144-cocycle-correction.md), and the fixed-compact convergence step of [the trajectory-metric note](P1144-trajectory-metric.md). The new matching criterion eliminates the inverse and forward spatial moduli from the selection test. The construction uses physical-coordinate extensions, as in the earlier relative-collar argument, but treats arbitrary finite overlaps and takes forward-track agreement as a quantitative selection certificate rather than requiring uniqueness of the target on overlaps.

## 1. Finite gluing lemma

Fix a finite family of compact spatial cores C_i, enlarged by fixed positive margins inside their chart domains. Require all charts on a compact time slab J to have one common anchor a. Let F_i(t,.) be actual full-dimensional local homeomorphisms on open neighborhoods of the enlarged cores, with F_i(a,x)=x and continuously varying maps and inverses. Fix an outer support neighborhood of the cores. Given an intended accuracy epsilon > 0, there is a matching tolerance delta > 0 depending only on the geometry, number of charts, and epsilon, not on any spatial continuity moduli of F_i or their inverses. Require that:
- absolute displacements of all F_i on the buffered domains are smaller than a sufficiently small fixed b, chosen from geometry independently of epsilon;
- on every enlarged label overlap, for all t in J, |F_i(t,x)-F_j(t,x)|<delta.

Then there is one ambient evolution G_t, G_a=id, agreeing on neighborhoods of the final cores with maps satisfying

    sup_{t in J, x in C_i} |G_t(x)-F_i(t,x)| < epsilon.

The inverses vary jointly continuously. On the first core G can be kept exactly F_1. The conclusion is closeness to the **same** anchored track throughout the slab, not just input-label closeness.

**Proof.** Let C_i^r denote the closed r-neighborhood. Use radii r_0 > ... > r_(2m) > 0 inside the fixed buffers. Their consecutive differences are bounded below by g > 0. During insertion of chart j, take r_old=r_(2j-4), r_patch=r_(2j-3), r_keep=r_(2j-2). Write

    O=int C_j^r_old intersect union_{i<j} int C_i^r_old,
    C=C_j^r_patch intersect union_{i<j} C_i^r_patch.

The old single embedding G is defined on the union of the old open cores. Let D1,D2 be suitable nested fixed compact neighborhoods of C in O, with gaps bounded below by a fixed fraction of g; for example use successive small closed distance-neighborhoods of C in O. When C is empty no correction is needed. Otherwise b can be fixed sufficiently small that F_j(t,C) lies in int D1 and D2 lies inside F_j(t,O). For the latter inclusion, for each z in D2 take a fixed-radius closed ball about z contained in O with radius exceeding b; Brouwer applied to x -> z + x - F_j(t,x) on that ball produces a preimage. This also verifies uniform margins. On a neighborhood of D2 define the embedding

    h_t = G_t composed with F_j(t,.)^{-1}.

At y=F_j(t,x), x in O, any old chart i containing x gives

    |h_t(y)-y| <= |G_t(x)-F_i(t,x)| + |F_i(t,x)-F_j(t,x)| < alpha_i+delta.

Here alpha_i is the previously chosen tolerance on that chart; this inequality is in **output** coordinates and contains no input or output modulus. Apply the relative extension lemma on fixed D1 inside D2 to obtain an ambient correction E_j(t), identity at a and ordinarily sup-small (<alpha_j). It agrees with h_t on D1. Thus E_j(t) F_j(t) coincides with G_t on C, and the two maps patch on the open sets of radius r_patch. The patch is injective on the union at radius r_keep: any pair of colliding source points has mutual distance <=2(b+max alpha_i) < g. Therefore both belong to the same larger radius-r_patch open core of any chart whose radius-r_keep core contains one of them; there the patched map is one injective embedding. Invariance of domain gives a local open embedding on the retained domain. Parameter-continuity for inverses on moving open domains follows by invariance of domain on the product with time, extending the time parameter constantly beyond the slab if needed. The new chart has physical error <alpha_j everywhere retained. Old charts keep their maps exactly. Triple overlaps are handled by using the already single map G, not by picking pairwise alignments.

Working backwards in this finite induction, choose the alpha_i from the fixed relative extension neighborhoods and thresholds with alpha_i < epsilon and small enough for the final extension and the radius gaps. Choose delta smaller than the remaining thresholds. The final local map is within b+max alpha_i of the inclusion; a last relative extension retains it on the final cores and extends to the ambient space with the predetermined outer support. Its desired global displacement bound is a fixed fraction of the geometry margin, not epsilon. Choose b and all alpha_i below this fixed extension threshold. In particular b need not tend to zero as epsilon tends to zero. This proves the lemma.

## 2. Finite time tests and the implication for P1144

If F_i have a common ordinary time modulus omega at the anchoring labels in the relevant overlaps, and Q is a finite time net of radius h, then the maximum forward matching error is at most

    max_{q in Q} sup_x |F_i(q,x)-F_j(q,x)| + 2 omega(h).

It also suffices to match a selected set of chart pairs. At every tested label x, the graph on the charts containing x must be connected by selected edges whose matching estimates actually hold at x. A simple path has at most m-1 edges, so an edge budget delta/max(1,m-1) yields the full pair bound. On a star-shaped overlap this permits one auxiliary overlap reference rather than all pair comparisons. Connectivity of the abstract cover nerve is not enough: the intermediate charts must all contain the label being tested, within their buffers.

Thus for any prescribed delta take h first with 2 omega(h) < delta/2, and require mismatch < delta/2 at these **fixed times**. This test still quantifies over every label of the buffered overlap. Replacing the label continuum by a finite net would need extra control; it is not justified by a temporal modulus.

To use the lemma on a fixed spacetime compact, choose finitely many short slabs with buffered chart cores covering it and neighboring points, with fixed margins, before choosing indices. Shortness is set by the ordinary-time modulus of the admissible local approximant tails and by b (not by the desired epsilon). Require the following joint selection: local references pass the prescribed fixed-compact upper graph tests and have forward matchings at the common anchor labels and at the fixed observation times. Apply the lemma on each slab and compose the actual ambient evolutions, using G_t G_s^{-1} for transport between times s and t in a slab. This also defines one global ambient evolution after extending stationarily beyond the finitely many slabs.

All five axioms for its graph restrictions follow as in the preceding notes: restrictions and gluing preserve the same unique ambient label, openness gives short bilateral existence at every point and inversion gives uniqueness. On a fixed compact, extract convergent interval endpoints and labels from the compact range by continuity of the inverse; forward continuity then gives the graph compactness axiom, including point domains.

For the fidelity test, any portion of a global graph in a smaller buffered chart on one slab shadows the genuine reference graph with its **slab-anchor label** up to epsilon, including partial intervals not containing the anchor. This uses the fixed buffer and the absolute displacement bound to put that label in the enlarged core. The shadow yields the common time modulus up to 2 epsilon on that piece; first exits from a smaller buffered neighborhood are ruled out uniformly for short enough times. At slab seams the triangle inequality supplies the same equicontinuity conclusion because on each tested compact the number of slabs is fixed while epsilon tends to zero. For any converging sequence of graphs in the tested compact, use this local equicontinuity and endpoint compactness to exclude nonfunctional or discontinuous limits; restrict the resulting graph to finitely many pieces in the smaller charts and split at the fixed slab seams. On each such piece upper convergence of the shadows gives membership in the target. The restriction and gluing axioms recover membership of the complete graph. Singleton intervals follow from local existence and restriction. Exhaustion with accuracy tending to zero gives the original upper graph convergence on each fixed compact, provided the joint selection is possible. This criterion fixes the geometry, finite observation times and tolerances before choosing local reference indices. It does not assume the observation dominance inequality from the trajectory-metric note, nor a global speed bound.

## 3. Strict separation from the inverse-transition test

Choose a>0 small relative to any fixed displacement budget, and n>=2. On R let p_n be increasing and piecewise linear: x/n on [-a,a]; the identity for |x|>=2a; and affine in the two joining intervals. On [0,1] define two homeomorphic evolutions from the common anchor 0:

    F_n(t,x) = (1-t)x + t p_n(x),
    G_n(t,x) = F_n(t,x) + ta/(2n).

Their full forward-track discrepancy at every same label is at most a/(2n). Both have time Lipschitz constant at most 2a, so the space of all 2a-Lipschitz paths is a single legitimate target containing their restrictions; stationary paths furnish its global approximant. Yet

    |G_n(1,.)^{-1}(F_n(1,0)) - 0| = a/2,

since G_n(1,-a/2)=0. At time 1 the inverse amplifies shrinking physical discrepancies to a fixed label error, even on a fixed compact. This separates the new forward matching test from the earlier small-inverse-transition test. It is not a counterexample to P1144.

Matching at the two endpoints only is invalid even with a common time modulus: the identity path family and x -> x + a min(2t,2-2t) agree at t=0,1 but their discrepancy at t=1/2 is a. The finite observation estimate is additive; an arbitrarily fine finite time grid is allowed, not a fixed two-time witness.

## 4. Remaining problem

It is still open here whether **local approximability by unique spaces in Filippov's upper-closure sense yields the existential forward matching selection**. The opposite constant translations are already a test against forcing arbitrary preselected local witnesses to match; the finite extension now removes the further requirement of controlling a possibly diverging inverse or forward modulus. The Cantor increment example is bypassed rather than contradicted: on a fixed slab we compare a whole anchored track, not a chain of independently resampled increments; the number of slabs on a tested compact is fixed as errors tend to zero. The geometric extension is a written proof, not a Lean formalization. The accompanying Lean file checks elementary matching, observation and compression inequalities only.
