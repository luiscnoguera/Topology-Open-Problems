# m370, m371, m375, m376, m384 — Pair orientation and compact selection

**Visual proofs**

- [m370: Alternating comparisons obstruct weak orderability](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/333a86f4c39842ff0638277697a0221e0e8a6368/media/proof-series/m370-visual-proof.mp4)
- [m371: Locally compact weak selection without weak orderability](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m371-visual-proof.mp4)
- [m375: No coarsest Hausdorff selection topology](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m375-visual-proof.mp4)
- [m376: Strict rays recover the topology](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m376-visual-proof.mp4)
- [m384: A continuous minimum on compact sets](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m384-visual-proof.mp4)


Luis Noguera research project, December 2026. Five exact questions of Chapter 17, Gutev–Nogura, Michael's selection problem. Draft pp.162–168, PDF pages 172–178 (one based), visually checked in the [public draft](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf). All answers are in ZFC. No priority claim. Final-edition marginal numbers are not asserted here.

Throughout, a tournament a ≺ b means that the weak selection on {a,b} returns a (for distinct points). For a Hausdorff space a sufficient and necessary condition for continuity is that every distinct pair with a ≺ b has disjoint open neighborhoods U,V with every u in U preceding every v in V. Necessity follows by separating a,b by open sets and taking a Vietoris basic neighborhood of the pair on which the chosen point stays in the neighborhood of a. Sufficiency follows by restricting U to an arbitrary prescribed neighborhood of a. At a singleton continuity follows because every subset contained in an open neighborhood has its selected point there.

## m370
Question 2: does a continuous weak selection force weak orderability (a coarser linear order topology)? **No.**

## m371
Question 3: does the same implication hold for locally compact spaces? **No, by the very same space.**

### One construction for both questions

Credit: Hrušák and Martínez-Ruiz, [Selections and weak orderability](https://doi.org/10.4064/fm203-1-1), Fund. Math. 203 (2009), 1–20, Lemma 2.1, Propositions 2.2–2.4, Lemmas 2.5–2.6 and Theorem 2.7. [Author PDF](https://www.matmor.unam.mx/~michael/reprints_files/Hrusak-Martinez-selections%20and%20weak%20orderability.pdf). We retain their binary-tree and almost-disjoint-family mechanism, but use alternating order comparisons instead of their Dedekind-cut extraction, with all singleton-alignment requirements imposed during the same recursion.

A countable tournament T with the finite extension property exists: for every pair of disjoint finite subsets F,G, there is a vertex v outside both with f ≺ v ≺ g for all f in F and g in G. Construct it in finite stages by fulfilling all requirements over the vertices seen so far, adding fresh vertices with prescribed incident arrows and orienting all other new pairs arbitrarily. Repeat forever. The following elementary facts use only this property.

1. Every set of vertices satisfying a prescribed finite pattern to fixed vertices, excluding the fixed vertices, has the extension property in its induced tournament: combine the prescribed pattern with the new finite requirements. Such a set is infinite. Deleting finitely many vertices also preserves the property, by adding the deleted vertices to the requirements.
2. If an extension-property set is partitioned into two parts, at least one part has the extension property. Otherwise choose finite requirements F_i,G_i within each part with no witness in that part. Their unions are disjoint finite requirements; the witness in the entire set must belong to one of the parts, contradiction.
3. Such a set has a directed triangle (first choose a pair a≺b, then find c with b≺c≺a). For any linear order on its vertices, the triangle has an arrow pointing forward and an arrow pointing backward in that order; otherwise all arrows on it would be consistent with the linear order or its reverse.

On the countable binary tree D=2^{<ω}, orient pairs of comparable distinct nodes according to a copy of T on their lengths. Orient incomparable nodes by their first differing bit (0 precedes 1). Each infinite branch B has the extension property in its induced tournament; different branches are disjoint except for a finite initial segment, and all sufficiently late nodes of one precede all sufficiently late nodes of the other or conversely.

There are continuum many branches and at most continuum many linear orders on D, so assign each linear order L on D a distinct branch B_L. Enumerate D as d_0,d_1,... . In B_L build pairs a_i,b_i and nested extension-property residual sets R_i. Start with R_0=B_L. At stage i first remove d_i from R_i and partition the rest by its arrow orientation toward d_i. Keep a part S_i with the extension property by facts 1–2. By fact 3 choose distinct a_i,b_i in S_i with a_i≺b_i, such that a_i <_L b_i for even i and b_i <_L a_i for odd i. Let R_{i+1} be the subset of S_i with a_i≺v≺b_i, excluding a_i,b_i. Fact 1 ensures the next stage is possible.

Let A_L={a_i:i∈ω} and B'_L={b_i:i∈ω}. They are disjoint, infinite and a_i≺b_j for all i,j: for i<j this follows from the constraint a_i≺b_j, and for j<i from a_i≺b_j in the residual at stage j. For each d∈D both sets have an eventual constant orientation to d, because the stage associated to d restricted both sequences and all future residuals to one side. For different orders, the two branches ensure eventual constant orientation between any corresponding sets. Thus the family H of all A_L,B'_L is almost disjoint, its distinct members have uniformly oriented tails, and each member has uniformly oriented tails toward every isolated node.

Construct the Mrówka–Isbell space X=D ⊔ H, where D is discrete and a basic neighborhood of H∈H consists of the new point H and all but finitely many isolated nodes in H. Distinct new points have disjoint tail neighborhoods by almost disjointness; a node and a new point are separated by omitting that node from the tail. Each basic neighborhood of a new point is a compact convergent sequence with its limit: an open cover has a member containing the limit and all but finitely many nodes, and finitely many further members suffice. The basic neighborhoods are clopen: at every other new point its tail can avoid the given member by almost disjointness. Hence X is Hausdorff, zero-dimensional, locally compact, first countable and separable.

Extend ≺ from D to X by the eventual orientation of tails and of single nodes toward tails. This is well defined by the construction. The necessary uniformity also holds when neighborhoods contain the new points themselves: a uniform comparison of two tails implies the corresponding eventual comparisons of each node with the other new point. For any distinct pair of new points choose disjoint uniformly oriented tail neighborhoods; for a node and a new point choose the singleton and the appropriate tail. The continuity criterion above proves that the resulting weak selection on F_2(X) is continuous.

Suppose a linear order < on X has its order topology coarser than the given topology. Its restriction L to D has the associated pair A_L,B'_L. The sequences (a_i) and (b_i) converge in X to these distinct new points, hence also in the coarser order topology. In any linear order topology, two ordered distinct limits have neighborhoods all of whose points are strictly ordered in the same direction: if an intermediate point exists, use its two strict rays; otherwise use the rays bounded by the two limits, which are disjoint and correctly ordered. Therefore eventually a_i<b_i for all i or eventually b_i<a_i for all i. The alternating comparisons built for L contradict either conclusion. No compatible linear order exists. This single locally compact witness resolves both questions.

## m375
Question 7: must there be a coarsest Hausdorff topology, below the original topology, preserving continuity of a specified weak selection? **No.**

Credit: Hrušák–Martínez-Ruiz, [Spaces determined by selections](https://doi.org/10.1016/j.topol.2009.06.016), Topology Appl. 157 (2010), 1448–1453, Proposition 3.3. [Author PDF](https://www.matmor.unam.mx/~michael/reprints_files/spaces-determined-by-selections.pdf). The following explicit two-sequence tournament supplies a separate witness for the discontinuity, and we reconstruct the intersection argument.

For any tournament, write τ_s for the topology generated by its strict rays. It is Hausdorff: for x≺y, if x≺z≺y use the opposite rays at z; otherwise use {u:u≺y} and {v:x≺v}, whose intersection is empty. Every Hausdorff topology preserving continuity contains the rays, by the uniform-neighborhood criterion.

For each point x, form a topology τ_x in which all other points are isolated, and the neighborhoods at x are those containing a τ_s-neighborhood of x. This topology contains τ_s and is Hausdorff. The selection is continuous: for a pair containing x and an isolated point y, the ray at y supplies a neighborhood of x with constant orientation to y; all other distinct pairs are isolated. A set open in every τ_x is τ_s-open since at each of its points it contains a τ_s-neighborhood. Thus the intersection of all τ_x is τ_s.

Take the discrete set D'={a,b} ⊔ {a_n,b_n:n∈ω}. Orient each side by the increasing order of indices with the limit point at the top of its side. Across sides, every point of the a side precedes every point of the b side, except that b_n≺a_n for each n. In τ_s, a_n→a and b_n→b: for a fixed ray containing the respective limit, comparisons with its fixed bound agree eventually, because the only cross exceptions have a single matching index. Finite intersections of rays inherit this property. Consequently {a_n,b_n}→{a,b} in the Vietoris topology (check any finite open hit and upper containment conditions). But the selected b_n converge to b, whereas the selection at {a,b} is a. Since τ_s is Hausdorff and a≠b, this violates continuity. Starting with the discrete topology, every τ_x is a coarser admissible topology. A coarsest admissible topology would have to contain τ_s and lie inside their intersection, hence equal τ_s, contradiction.

## m376
Question 8: does there exist a noncompact space, not both connected and locally connected, for which every continuous weak selection generates the original topology by its rays? **Yes; even neither connected nor locally connected.**

Credit: Hrušák–Martínez-Ruiz (2010), Example 3.8 above. We reconstruct the interval-components argument with a separated-gap variant and explicit finite-exclusion step. Let C_0=(-1,0], and for n≥1 let C_n=(1/(2n+1),1/(2n)). Take X=⋃_{n≥0} C_n as a subspace of R. The ordinary minimum is a continuous weak selection. The space is not compact (it is not closed in R), not connected (the positive intervals are clopen), and not locally connected at 0 (every neighborhood contains positive intervals while no connected subset containing 0 meets them).

Let s be any continuous weak selection and ≺ its tournament. On each interval C_n it must be either min or max: the orientation of pairs (u,v) with u<v is locally constant by the continuity criterion, and that triangle is connected. Between distinct intervals, orientation is constant on the connected product C_i×C_j. Every generated ray is open in X. At each point except 0, choose bounds on either side within its own interval in the selected orientation. Their two rays intersect only that interval because every other interval compares uniformly to both bounds. Hence the generated topology recovers the original neighborhoods there.

At 0 reverse all arrows if necessary (this leaves the ray topology unchanged) so that C_0 has increasing orientation. Given a basic neighborhood of 0, choose a∈(-1,0) inside it and N so large that all C_n, n≥N, lie inside it. By continuity at (a,0), sufficiently late C_n satisfy C_0≺C_n: each compares uniformly to a and eventually contains only points lying in the chosen neighborhood of 0. For every j with 1≤j<N and C_0≺C_j, fix t_j∈C_j. Continuity at (0,t_j) gives C_n≺C_j for all sufficiently late n, again by uniform comparison. There are only finitely many such j, so choose one sufficiently late n, and z∈C_n. The two rays {u:a≺u} and {u:u≺z} contain 0. Their intersection excludes the part of C_0 at or below a, all early components C_j≺C_0 by the first ray, and all early components C_0≺C_j by the second ray. The remaining points lie in the prescribed neighborhood. This proves equality of topologies for every continuous weak selection, including the stronger disconnected/non-locally-connected reading.

## m384
Question 17: for second countable totally disconnected X, is there a continuous selection on the nonempty compact subsets C(X)? **Yes.**

Use the chapter's explicit definition of totally disconnected on draft p.167: every singleton is an intersection of clopen sets (total separation in some modern terminology). No assertion for the weaker convention of singleton connected components only is made. The exact compact domain is defined on draft p.161.

For each distinct ordered pair choose a clopen C separating its first point from its second. The open rectangles C×(X\C) cover X² minus its diagonal. That subspace is second countable and therefore Lindelöf. Take a countable subcover and enumerate the clopen sets C_i involved (repeat or pad if finite). The function

    h(x)=Σ_{i≥0} 2·1_{C_i}(x)/3^{i+1}

is continuous by uniform convergence and injective: if the first differing bit is at i, its contribution 2/3^{i+1} exceeds the largest possible tail difference 1/3^{i+1}. This is a continuous injection into R, not a claim that it embeds the entire original space.

For every nonempty compact K, h[K] is compact and has a minimum. Injectivity makes its unique preimage s(K) a selection. To prove continuity in the original topology, let U be open around x=s(K). If K\U is nonempty, its compact image has minimum strictly above h(x); choose a real t strictly between them. If K\U is empty choose any t>h(x). Put V=U∪h^{-1}((t,∞)) and W=h^{-1}((-∞,t)). The Vietoris neighborhood {L:L⊆V, L∩W≠∅} contains K. For every L there, its selected minimum has h-value below t and belongs to V, hence belongs to U. Thus s is continuous. This proves the exact question without assuming X is zero-dimensional or its compact hyperspace is metrizable.

Credit: the classical weak-order/compact-minimum selection mechanism (Michael, Topologies on spaces of subsets, Trans. AMS 71 (1951), 152–182; see also Hrušák–Martínez-Ruiz (2009), start of §3, explicitly noting the compact minimum). Our contribution is the direct countable clopen separation and the Vietoris threshold proof at the exact scope; Gutev, [Weak orderability of second countable spaces](https://doi.org/10.4064/fm196-3-4), Fund. Math. 196 (2007), 275–287, gives the earlier weak-orderability result for second countable totally disconnected spaces; in conjunction with the classical compact-minimum selection it already supplies the answer. Our direct proof does not require its general weak-orderability theorem.

## Verification boundary

The Lean file checks the alternating-order obstruction (assuming eventual comparison), preservation of uniform orientation on smaller tails, intersection of pointwise topology tests at the set level, finite-exclusion at a late component and the minimum threshold implication. Full topology, infinite tournaments and real coding are proved in writing, not formalized end to end. No claim of historical novelty. Do not count m372–374 or m377–383/385 from these arguments.

Audit: [successful run 49248062456](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456) at `0749b038e0008b58a0b96ddc1f325c82867dcd64`. Five declarations compile: alternating_obstruction, cross_tail, intersection_test, two_ray_exclusion, minimum_threshold. Two axiom-free; the others use only standard Lean axioms. First run 49247764301 failed on reserved identifier `local`; corrected in audited revision. No bridge detector execution in this pass.
