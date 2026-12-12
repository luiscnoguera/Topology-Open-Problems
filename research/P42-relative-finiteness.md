# P42: relative finiteness and the two-radius budget

Scope: partial for Ponomarev's question, printed p. 11, Q7 in
[Open Problems in Topology II](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=23).
No new adjacent separation in ZFC is asserted. The older examples at
3/2, 2, and 5/2 are retained. This note approaches the higher steps by
replacing compactness of a piece with precisely the ambient finiteness
used in the covering and transfer arguments.

Use E = St(-,U) for an open cover U of X; a 5/2-member is E²(C) for C in U.
Refinements throughout are locally finite **open** covers.

## 1. A finite radius-two budget for ambiently bounded subsets

Call A subset X relatively feebly compact for this note if no locally
finite sequence of open sets of X all meet A. In a Tychonoff space this
means exactly that every continuous real-valued function on X is bounded
on A. For one direction, an unbounded function gives a locally finite
sequence of inverse images of separated real intervals meeting its image
of A. For the other, select a point a_i in each open set V_i intersect A,
and a continuous [0,1]-valued function equal to 1 at a_i and 0 off V_i.
The nonnegative locally finite sum of these functions weighted by i+1 is
continuous and unbounded on A. This condition is **ambient**; it does not
require continuous functions defined only on A to be bounded.

**Relative radius-two budget.** For every open cover U of X, there are
finitely many C in U whose E²(C) cover such an A.

Suppose not. At stage j choose a_j in A outside all previous E²(C_i)
and choose C_j in U containing a_j. An original cover member W cannot
meet C_i and C_j for i<j. Indeed if W meets C_i it lies in E(C_i);
then meeting C_j forces C_j subset E²(C_i), contradicting the choice
of a_j. Thus at each x any W in U containing x is an open neighborhood
meeting at most one selected C_i. This is a locally finite sequence of
opens meeting A, a contradiction. The same argument covers the closure
of A: choose a_j in that closure; the open C_j still meets A.
This extends the usual finite budget proof for pseudocompact spaces to
subsets which need not be pseudocompact in their own topology.

## 2. New sufficient regimes

**Closed-map 5/2 theorem.** Suppose f:X→Y is a continuous closed
surjection, Y paracompact, and each fiber is relatively feebly compact
in X. Then X is 5/2-sr-paracompact. Neither openness of f nor internal
pseudocompactness of its fibers is required.

For a cover U, choose by §1 a finite set of labels D_y such that the
union G_y of their E²-stars contains f⁻¹(y). Closedness makes
N_y = Y \ f[X \ G_y] open, containing y, with f⁻¹(N_y) subset G_y.
Take a locally finite open refinement (R_j) of (N_y). For each j choose
y(j) with R_j subset N_y(j), then intersect f⁻¹(R_j) with each of the
finitely many stars for D_y(j). These intersections cover X. The outer
pullback family is locally finite by continuity, and finitely many
intersections over each outer piece preserve local finiteness. This is
a refinement of the required 5/2-cover for the original, arbitrary U.

The weakened fiber assumption is genuine. For an infinite maximal
almost disjoint family M on the natural numbers, its Ψ-space X is
pseudocompact, but the closed discrete subspace of M-vertices is not.
Send n to 1/(n+1) and every vertex to 0 in the usual convergent sequence.
This map is continuous by the tail neighborhoods. It is closed: if the
image of a closed set misses 0 but accumulates at 0, that closed set
contains infinitely many natural numbers, hence has a vertex in its
closure by maximality. All fibers are relatively feebly compact since X
is pseudocompact, including the nonpseudocompact zero fiber. This example
shows the strict difference in hypotheses, not a new strict level of P42.

**Countable ambient decomposition.** Suppose X is a countable union of
relatively feebly compact subsets. Then X is 7/2-sr-paracompact, and if
X is countably paracompact it is already 5/2-sr-paracompact.
For each U, §1 gives a countable cover by E²(C_i). In the countably
paracompact case take a locally finite open refinement directly.
Otherwise closure(E²(C_i)) is contained in E³(C_i): any covering
neighborhood of a closure point meets E²(C_i). The countable shell
construction in P42-sharp-shells.md for A_i=E²(C_i), B_i=E³(C_i)
gives an open locally finite refinement of the 7/2 family.
Thus no strict step at level 4 or above occurs in this countable-union
class, and none at level 3 or above in its countably paracompact subclass.
This does not by itself decide the steps 3 and 7/2 in the larger class.

## 3. New quotient obstruction: countably compact fibers suffice

**Quotient theorem.** Continuous open closed surjections with countably
compact fibers preserve n-sr-paracompactness at every level in the book.
This extends the compact-fiber quotient argument of FiftyBatch07.md.

The decisive closure-contact fact holds for any locally finite indexed
family (V_i) in X. Its closures are locally finite: an open neighborhood
meets a closure only if it meets the original set. A countably compact
fiber F can meet only finitely many closures. Otherwise choose distinct
indices i_k and x_k in F intersect closure(V_i_k). In a countably compact
space every sequence has a cluster point (intersect the closed closures
of all its tails). Its neighborhoods cannot meet only finitely many
terms. But in X some neighborhood of that cluster point meets only
finitely many closures, a contradiction.

For y in Y, let J_y be the finite set of indices whose closures meet
F_y. The union K of all other closures is closed because they form a
locally finite family of closed sets, and K misses the fiber.
Y \ f[K] is an open neighborhood of y by closedness of f, and meets
only the images f[V_i] for i in J_y. This proves that the actual image
family is locally finite, not just point-finite. For an open cover of Y,
pullback by the surjection commutes with stars and their finite iterates,
for both point centers and member centers. Apply n-sr in X to the
pulled-back cover. Openness gives open images, and the local finiteness
proof gives a refinement of the same-level star cover in Y.

The key distinction is between a fiber meeting finitely many V_i and
meeting finitely many **closures**. Point-finite incidence with the
actual images is not the needed neighborhood statement. On the usual
convergent sequence the singleton nonlimit points form a point-finite
open family that is not locally finite at its limit.

## 4. A countable incidence collapse without meta-Lindelöfness

Assume X is countably paracompact. Suppose for every open cover U there
is an open refinement W such that, for each point x, the star
O_x = St({x}, W) has a countable family of incident W-labels with union
dense in O_x. A sufficient way to obtain the latter condition is that
each O_x is weakly Lindelöf. Then for every integer m≥2, if X is
m-sr-paracompact it is (m−1/2)-sr-paracompact.

Fix x and let D_x be the union of the selected labels through x.
An open W-member meets O_x iff it meets D_x, since D_x is dense in
O_x. Thus one star operation erases the difference exactly, and for
m≥2,
St^m({x},W) = ⋃ {St^(m−1)(C,W) : C is one of the selected labels at x}.
Apply this to each member P_i of a locally finite open m-refinement.
Enumerate the countably many resulting open intersections H_{i,k}
over P_i. The increasing cover D_n = ⋃_i ⋃_{k≤n} H_{i,k} has a locally
finite open refinement (R_j) by countable paracompactness. For each j
choose n(j) with R_j subset D_n(j), and use the pieces
R_j intersect H_{i,k} for k≤n(j). At any point a neighborhood sees
finitely many R_j and P_i; for each pair there are finitely many k.
The pieces refine the (m−1/2)-cover for W and hence for U.

The star-density refinement condition genuinely does not demand a
point-countable refinement. In a separable space each open point star
is separable (intersect a fixed countable dense set with it), hence its
incident labels have a countable subfamily with dense union. Take a
Ψ-space of an uncountable MAD family, obtained by extending the
almost-disjoint family of branches of the countable binary tree.
For the cover by standard arm neighborhoods and isolated singletons,
each open refining piece contains at most one arm vertex and meets the
countable dense set of isolated points. If the family were
point-countable it would be countable, so could not cover all vertices.
This example separates the refinement premises; no claim of countable
paracompactness of this example is needed.

## 5. What remains

To settle unrestricted P42, an example at level 3 must still be
3-sr for every cover and fail 5/2 for a specific cover, or we must prove
the collapse without any of these structural assumptions. Above level
7/2, the countable ambient decomposition is now ruled out entirely.
The search should therefore not try to raise the first level by simply
assembling countably many ambiently bounded pieces in a countably
paracompact space, or by taking a closed map to a paracompact space with
bounded fibers. The quotient theorem also rules out any proposed
higher-level example that maps openly and closedly with countably
compact fibers onto a space that already fails the proposed upper level.

`P42RelativeFiniteness.lean` checks the separated-label local finiteness,
the finite relative budget, the closure-contact argument and the
image-family step. It also checks the full closed-map 5/2 upper bound
for arbitrary open covers. The countable-decomposition theorem, the
all-level star-transfer wrapper, the star-density collapse and the
Ψ-space example remain written proofs.

## Detector evidence

The detector at dd9b452a46879e386812957fa04b52b9cfdd921f returned
`LocallyFinite.isClosed_iUnion` by catalogue retrieval and proved both
typed checks through its `--lean-goal` command. It chose
`LocallyFinite.closure h` and `LocallyFinite.isClosed_iUnion h hc`
at rank 1, with Lean's standard axioms only. These are the two closure
facts needed to remove all bad contacts at once. The finite-budget
argument and the topological reduction were not generated by the detector.
