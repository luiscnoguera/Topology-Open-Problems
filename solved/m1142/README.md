# m1142 · An open-set test for Namioka spaces

**Visual proof**

- [m1142: Open-set rows detect Namioka](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/2b664eb68e37e522c296e05aee1608ddf2f33683/media/proof-series/m1142-visual-proof.mp4)


Luis Noguera · [Chapter 50 Q8.2, p. 554](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=564). Characterize X such that every separately continuous real map on X × K, K compact Hausdorff, is jointly continuous at every point of G × K for some dense Gδ set G in X.

## Criterion using only the topology of X

Use any nonempty family I of rows of open sets L(i,r), H(i,r), indexed by rational r. Require for each row:

* L(i,r) is empty for r ≤ 0 and all of X for r > 1. H(i,r) is all of X for r < 0 and empty for r ≥ 1.
* L(i,r) is the union of L(i,t) over t < r and H(i,r) the union of H(i,t) over t > r.
* L(i,r) and H(i,r) are disjoint. For r < s the sets L(i,s) and H(i,r) cover X.

Write L(x,r) for the indices whose r-low open contains x, and H(x,r) analogously. Apply the following filter to the family. For each ultrafilter p on I, x in X and rationals r < s:

1. If L(x,r) belongs to p then x has a neighborhood V with H(z,s) outside p for every z in V.
2. If H(x,s) belongs to p then x has a neighborhood V with L(z,r) outside p for every z in V.

**Finite alternative to the ultrafilter test.** For each x, r < s, and every choice of one z_V in each neighborhood V of x, finitely many of these choices must already prevent any row low at x at threshold r from being high at all the chosen points at threshold s. Require the same with high and low interchanged. Indeed failure means the corresponding index sets together with L(x,r) have the finite intersection property. Extend to an ultrafilter to contradict rule 1. Conversely failure of rule 1 picks one such z_V in every V with all corresponding sets in p. Rule 2 is symmetric. Thus one can use only finite incidence tests on open sets and neighborhood choices on X.

For every family passing this filter, form O_n for n ≥ 1 by taking the union of all open V for which **no single row** has both a low hit on V at r and a high hit on V at s with s−r > 1/n.

**X is Namioka iff the intersection of the O_n is dense for every such table.** One can restrict to at most |τ(X)|^ℵ₀ distinct rows. There is no compact parameter, product map or unspecified topology on the index set in the test. Requiring density of the intersection itself avoids any separation or Baire convention on X.

## Proof

The row axioms recover continuous u_i:X→[0,1] by taking at x the infimum of the rationals with x in L(i,r). Roundedness and the two separation rules give precisely L(i,r) = {u_i < r} and H(i,r) = {u_i > r}. For example if u_i(x) > r choose t strictly between them and use the cover rule with r,t. Conversely membership in H(i,r) implies membership at some larger threshold and excludes low membership there.

The filter is equivalent to continuity of every pointwise ultralimit u_p. Indeed, if u_p(x) < r < s, the first rule gives u_p ≤ s nearby. Arbitrarily small slack and the reverse rule give continuity. Conversely membership of L(x,r) in p gives u_p(x) ≤ r. Continuity gives u_p < s nearby and hence excludes high membership in p. The other sign is identical. Thus the pointwise closure K of the rows in the compact cube [0,1]^X consists of continuous functions: every closure point arises by extending the finite-coordinate neighborhood traces to an ultrafilter. Duplicating rows does not change this closure.

The test for V says exactly that the oscillation on V of each row is at most 1/n by rational interpolation. This estimate survives pointwise closure since each two-coordinate inequality is closed. If X is Namioka apply it to evaluation on X × K. At any x in the resulting dense set, joint continuity along the compact fiber gives a neighborhood V of x where all rows have oscillation at most 1/n. Indeed take rectangles of value diameter less than 1/n around the points of the fiber, cover the second factor finitely and intersect the corresponding first neighborhoods. Thus x belongs to every O_n.

Conversely, for a separately continuous real map, compose with a homeomorphism of the real line onto (0,1). Its sections form a compact pointwise family by continuity in the parameter, hence pass the filter. At x in the dense Gδ intersection, all sections vary by arbitrarily little on a common neighborhood. Continuity in the parameter at x now gives joint continuity at every (x,y) by the triangle inequality. Undo the homeomorphism. Empty products are automatic.

This uses the local uniform estimates of [m1463](../m1463/README.md) and pointwise reconstruction of [m1464](../m1464/README.md). The classical evaluation correspondence and compactness of the cube are inputs. [Audit scope](../../research/Compact-trace-audit.md). No priority claim.
