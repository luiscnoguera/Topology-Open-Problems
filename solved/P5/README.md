# P5 · Divisibility by open sets

**Visual proof**

- [m4 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6a28088c13ee06ebeb35b310827c30dab63fd5a2/media/proof-series/m4-visual-proof.mp4)

Luis Noguera · ZFC · Chapter 1 [printed Q4, P5](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=17) · [draft m4](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=14)

**Theorem.** Use the [marked order, side test and directed families of P4](../P4/README.md). A GO-space is divisible by open sets iff it passes test 1 and every such family admits a countable coloring in which, for each color, the sources approached by an arm of targets of that color form a countable union of discrete subspaces. There is no bound on their cardinality.

The singleton argument and arm lemma of P4 apply verbatim. Given an open divisor of the set of sources, color each pair by the first member containing the source and omitting the target. No target of that color can approach any source of the color.

Conversely color all pairs from A to its complement. For each color the complement of the closure of its targets handles every nonexceptional source of that color. For each discrete piece D of exceptional sources take open neighbourhoods Uₚ with Uₚ ∩ D = {p}. To ensure disjointness, take them convex and shrink by the following rule. For every consecutive pair in D with a point between, choose one such point and trim the two neighbourhoods to the strict opposite sides of that point. For adjacent points in X use the strict rays excluding the opposite point. Each member needs at most two trims. Nonconsecutive members were already disjoint by convexity and the intervening member of D.

Take a decreasing countable base inside each resulting neighbourhood. At each stage union the corresponding basic sets over D. These open sets contain D and intersect in exactly D by disjointness. Every target is outside D, hence omitted at some stage. Collecting all colors and pieces gives a countable open divisor with the prescribed orientation. Thus even the zero-exception version is equivalent. Unlike the two-arm condition, this test ignores common limits that are absent from the sources.

[Cleavage.p5](../P4/Arms.lean#L26) certifies the zero-exception equivalence for first-countable spaces. The order translation and repair of discrete pieces are written proofs. [Audit and detector scope](../P4/README.md#certification) · [Axioms](../P4/axioms.txt).
