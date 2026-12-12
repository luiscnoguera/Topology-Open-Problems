# P49: a fixed-lattice arithmetic characterization

## Exact question and provenance

Bonanzinga and Matveev, Chapter 2, Question 12, printed p. 12, problem 49 in *Open Problems in Topology II* (2007), ask for a characterization of the subsets X of the real line for which the Niemytzki plane restricted to X on the bottom line has property (a). The upper half-plane is retained in its entirety. [Printed source, PDF page 25](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=25). We use the standard definition: for each open cover U and each dense D, some closed discrete E contained in D has star equal to the entire space.

**Result:** an exact ZFC arithmetic characterization on the real set X, using a single fixed countable lattice and two point-indexed radius functions. This is not a cardinal-invariant-only classification. We do not assert priority. Earlier sufficient conditions include the small-cardinal result of Just, Matveev and Szeptycki, *Some results on property (a)*, Topology Appl. 100 (2000), 67–83, reported for the restricted-height version by Matveev in [On spaces in countable web](https://arxiv.org/abs/math/0006199). That report is background, not a dependency of the proof. The book explicitly records the question as attributed to P. Szeptycki. We did not locate a published statement of the precise arithmetic equivalence below; the literature search is not exhaustive.

## Characterization

Write H = R × (0,infinity), N(X) = H union (X × {0}), with the usual Niemytzki topology. For x in R and p=(u,v) in H put

    t_x(p) = ((u-x)^2 + v^2)/(2v).
    L = {(k 2^j, 2^j) : k,j in Z}.

Then N(X) has property (a) **if and only if** the following condition holds:

> For every function r:X -> (0,infinity) there exists s:X -> (0,infinity) such that for every x in X there are integers j,k with
>
>     (k 2^j-x)^2 + 2^(2j) < 2^(j+1) r(x),
>
> and, simultaneously for every y in X,
>
>     (k 2^j-y)^2 + 2^(2j) >= 2^(j+1) s(y).

Equivalently, every requested tangent disk has a point of L outside all the forbidden tangent disks. Both radius functions may be restricted to the countable set {2^(-n):n in N}: for the forward implication restrict r, and shrink each positive s to a smaller such value; for the reverse, choose a dyadic request below each given r. This is a test on X alone, using elementary inequalities, integer indices and functions into a countable alphabet. It quantifies neither over topologies, dense sets, open covers, nor discrete selections. The lattice never depends on X or the cover.

## Proof

A basic neighborhood of (x,0) consists of that point and the open disk tangent to the horizontal axis at x, with center (x,r) and radius r>0. Expanding the squared Euclidean distance gives precisely t_x(p)<r for p in H.

For E contained in H define:

* safety: for every x in X there is s_x>0 such that t_x(p)>=s_x for all p in E;
* box finiteness: E intersects each box B_m={ (u,v): |u|<=m, 1/m<=v<=m } in a finite set (m>=1);
* hitting r: for each x in X some p in E satisfies t_x(p)<r(x).

Safety plus box finiteness is equivalent to E being closed discrete in N(X). Indeed, at the bottom point, safety is exactly the existence of a basic neighborhood disjoint from E. In H, closed discreteness means that every point has a neighborhood meeting E in at most the point itself. The boxes are compact in H; finitely many such neighborhoods cover any box, proving finiteness. Conversely every point in H is in the interior of a sufficiently large box. A small neighborhood avoiding the finitely many other points of E in that box proves closed discreteness. This includes points not belonging to E.

### Relative perturbation lemma

For p=(u,v), q=(a,w) in H, call them near if v<=2w, w<=2v, and |u-a|<=min(v,w). Then for every real x,

    t_x(q) <= 16 t_x(p),    t_x(p) <= 16 t_x(q).

Indeed (a-x)^2 <= 2(u-x)^2+2(a-u)^2 and w^2<=4v^2, so the numerator for q is at most 2(u-x)^2+6v^2, hence at most 8 times the numerator for p. Also 2w>=v. The reverse inequality follows by symmetry. The same factor works for all x simultaneously.

If f:E->H takes each p to a near point, safety survives with each lower threshold divided by 16, and hitting r/16 becomes hitting r. Also box finiteness survives: if f(p) belongs to B_m, then 1/(2m)<=v<=2m, and |u|<=|a|+w<=2m (the weaker bound 3m also suffices). Thus preimages in E lie in B_(3m), a finite set. No injectivity of f is needed. These assertions are the substantive geometric bridge in Lean: score_le, transfer_safe_hit and transfer_box_finite.

Every p in H has a near point of L. Choose j with 2^j<=v<2^(j+1), then choose an integer k nearest to u/2^j. The horizontal error is at most 2^j/2. L is box-finite, since the height interval of a fixed box contains only finitely many dyadic powers, each with finitely many horizontal lattice points in the box. Every dense subset D of N(X) also has a point in H near p: the strict versions of the near inequalities hold at q=p and on a sufficiently small Euclidean open neighborhood of p.

### Necessity

Given r, take the cover by H and the single tangent neighborhood of radius r(x)/16 at each bottom point (x,0). Take D=H, which is dense, including if X is empty. The property-(a) witness E is contained in H. At each bottom point its unique covering member must meet E, so E hits r/16. E is safe and box-finite. Round each point to a near point of L. By the relative perturbation lemma the resulting set E' is safe, box-finite and hits r. Choose a safety threshold s_x for each x. For each requested disk choose the lattice point from E' that hits it. This proves the arithmetic condition.

### Sufficiency and reconstruction of the full star

Take an arbitrary open cover U of N(X) and an arbitrary dense D. For each bottom point x select a member U_x containing it, and a radius r(x)>0 with the tangent disk contained in U_x. Apply the arithmetic condition with request r/16. Let E_0 be the set of **all** lattice points satisfying every lower inequality t_y(p)>=s(y). It is safe, box-finite and hits r/16. The elimination of an unknown selected set is the equivalence lattice_threshold_iff in Lean. Choose a near point of D intersect H for each p in E_0. Its image E_1 is safe, box-finite, and hits r, so is closed discrete and U_x meets E_1 for each x.

Let W be the star of E_1 with respect to U. It is open and contains all bottom points, indeed all U_x. Its complement F is a closed subset of H. For every p in F and every x in X, t_x(p)>=r(x).

For each p in F choose an actual covering member U_p containing p and a Euclidean open neighborhood V_p of p contained in U_p intersect H such that every q in V_p is near p. The sets V_p together with H minus F cover the metric space H. By paracompactness of metric spaces they have a locally finite open refinement R. For each member R of the refinement meeting F choose an assigning V_p containing R (it cannot be subordinate solely to H minus F). Choose d_R in D intersect R, possible since R is nonempty and open in H and H is open in N(X). Set E_2={d_R}. It is locally finite in H: a neighborhood meeting only finitely many refinement members can meet only finitely many of these points. Hence E_2 is box-finite by compactness. For all x in X and each such selected point, t_x(d_R)>=t_x(p)/16>=r(x)/16, proving safety. Every z in F is in a refinement member R meeting F, and that R and d_R lie in the same original U_p. Thus F is in the star of E_2.

Finally E_1 union E_2 is contained in D, closed discrete (finite union of locally finite closed discrete sets, or take the minimum safety thresholds and add the finite box intersections), and its star is the entire space. This proves sufficiency with the original universal quantifiers, including the upper half-plane away from the bottom. For X empty, the arithmetic condition is vacuous and the last metric-space refinement gives the witness directly.

## Checks and limits

* A hitting set alone is insufficient: the vertical sequence (x,2^(-n)) accumulates at the bottom point x and fails safety. Safety alone does not force box finiteness: the points (0,1+1/n) have positive lower score at x=0 but accumulate in H. Absolute Euclidean error is not a valid replacement for relative perturbation: at height v, a fixed horizontal error e gives a score term e^2/(2v), unbounded as v tends to zero.
* Countable X satisfies the condition: enumerate distinct points x_n and choose p_n=(x_n,v_n) with 0<v_n<=2^(-n), t_(x_n)(p_n)<r(x_n)/16, and t_(x_i)(p_n)>=1 for all i<n. This is possible since x_i differs from x_n. Each boundary point has a positive common lower bound (finitely many earlier scores, all positive, and the later bound 1). Round to L as above. The finite and empty cases follow by the same construction.
* If |X| is the continuum, the criterion fails. There are at most continuum many subsets E of L that are safe. Assign to each such E a different x_E in X and take a positive r(x_E) smaller than its safety bound at x_E (the empty set has any bound). On unassigned x take r(x)=1. Every safe E fails to hit its assigned disk, contradicting the arithmetic condition, which would produce the safe set E_0 above. This is consistent with the known separable-space extent obstruction. It does not decide all intermediate cardinal cases.

The reduction does not claim a simple cardinal classification, nor that all property-(a) questions become arithmetic. It discards the identity of selected dense points and the metric open cover only after proving their recovery. Its reusable feature is uniform control of all tangencies under height-relative perturbations, combined with locally finite repair of the remaining part of the star.

## Verification boundary

The Lean companion P49TangentCompression.lean uses actual real coordinates, not finite samples. The algebraic score comparison, simultaneous safety/hitting transfer, box-finite transfer, and elimination of the selected lattice set are formalized. The elementary grid construction, equivalence of safety/box finiteness with closed discreteness, and the open-cover reconstruction via metric paracompactness are the written proof above. All four named declarations passed on [`bd56b25`](https://github.com/luiscnoguera/Topology-Open-Problems/commit/bd56b25f9cefd6c45d693966d7c7d8ff31bdfd1c), blob `3c93c40231ac7c4b18407f161dda1591bf361538`, [run 48947791764](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48947791764), job 150547619898, standard axiom allowlist only. During this cycle main independently integrated a stronger delta-set characterization at commit `9cf9bbef1acb5539ea890e6cc5aa4e34cd889b71`, with [its own audited module](https://github.com/luiscnoguera/Topology-Open-Problems/blob/9cf9bbef1acb5539ea890e6cc5aa4e34cd889b71/solved/P49/README.md). The present fixed-lattice proof is an alternative characterization, not another numbered closure; it is retained only on this research branch. No independent review or novelty claim.
