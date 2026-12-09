# Alternative representations and stress tests

## A. Sequential composition of feasibility languages

A cover predicate on finite increasing words is extension-monotone. Its complement with the empty root is a tree. The product witness lemma in [P1004](p1004-ordinal-product-bound.md) allows a two-level greedy automaton. A lexicographic pair of residual ranks is sufficient for termination; encoding that pair by ordinary ordinal multiplication makes the bound quantitative. This uses only the product witness implication, so the abstraction may transfer to other covering invariants with the same implication. Do not assume it applies to ordinary topological property C.

## B. Colored chain components

Use the separation convention d(A,B)>=r. For fixed scales r_i and a common diameter bound D, a cover witness is equivalent to a coloring c:X→{1,...,k} such that each monochromatic r_i-chain component in color i has diameter at most D. An r_i-chain has successive points at distance strictly less than r_i.

Forward: assign each point a color of some covering family containing it (take the least such index). Two points of that color at distance <r_i must be in the same member of that family, since different members are separated by at least r_i. Induction along a chain keeps it in a single member, of diameter at most D.

Backward: take the monochromatic chain components as the family for each color. Different components have no pair at distance <r_i, hence their infimum distance is at least r_i. They cover X and satisfy the diameter constraint. Taking the existential quantifier over D gives exactly W_X(s). If bounds initially vary by family, take their finite maximum.

This graph-language formulation makes the diameter obligation explicit and may simplify a Lean formalization or finite fixed-D search. For a finite metric space with no prescribed D, one color always suffices; numerical tests of finite spaces alone cannot detect transfinite dimension. This is a standard graph-coloring viewpoint, not a novelty claim.

## C. Why pointwise ranks do not provide a uniform family bound

Let T_n contain all increasing finite sequences of length at most n. Each root rank is n<=omega, but their union is the full increasing tree and has an infinite branch. Therefore bounding each rank by omega does not ensure the union has a countable rank. The analogous dimension family of integer lattices Z^n has unbounded finite dimension.

A second obstruction is diameter uniformity: every interval [0,n] is bounded, so has trasdim zero. For a fixed r>0, a single r-separated family covering [0,n] must consist of one nonempty member, since the interval is r-chain connected. Its diameter is n. No common D works for all n. Thus even a uniform individual rank of zero does not give uniform cover diameters for a metric family.

These examples reject a naive approach based on taking the union of all obstruction trees of bounded dimension. The product proof instead composes two fixed trees, while its ordinal bound depends only on their ranks.

## D. Research boundary

The first two approaches describe the same witness data at different levels: a combinatorial feasibility automaton and a pointwise colored-chain condition. The third gives counterexamples to a tempting but invalid uniformity shortcut. None solves unrelated problems merely by sharing a word such as compactness or dimension. Next target: isolate exactly which fibering hypotheses allow a rank-controlled block construction, then compare with quantitative decomposition complexity and APD profiles.
