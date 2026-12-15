# Problem 31 — affirmative implication

**Visual proof**

- [m30 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/56cdb5471b65d49c844885f74138968b841286fa/media/proof-series/m30-visual-proof.mp4)

**Status:** project-developed proof of the stated implication, with verified Lean structural theorem and written crosswalk to the original tree terminology. Independent review are not established.

## Original question

The second question of Q20, chapter 1, p. 6, in *Open Problems in Topology II*, asks whether a lexicographically ordered Aronszajn tree satisfying the countable chain condition in its order topology contains a Souslin subtree. See [publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf) and the related question in [Funk–Lutzer, Lexicographically Ordered Trees](https://www.math.wm.edu/~lutzer/drafts/LexOrdTrees.pdf), Section 5.

## Proof

Let T be the given Aronszajn tree and use its lexicographic order topology. Write T_t = {u in T : t <=_T u}. Each T_t is lexicographically convex, and the lexicographic order extends the tree order (see the cited Funk–Lutzer paper, Lemma 2.5 and proof of Lemma 3.7). Put

S = {t in T : interior(T_t) is nonempty}.

1. S is downward closed because a predecessor has a larger cone. Hence a node retained in S has exactly its original predecessors and rank.
2. For each countable ordinal alpha, take a node c at level alpha+2 and its predecessors a,b at levels alpha and alpha+1. In the lexicographic order a<b<c; all three are in T_a. Convexity makes (a,c) a nonempty open subset of T_a. Thus a belongs to S. Every level survives.
3. The levels and chains of S are countable, inherited from T.
4. For incomparable nodes s,t, the cones T_s and T_t are disjoint: a common successor would have comparable predecessors. Consequently any antichain A in S gives pairwise disjoint nonempty open sets interior(T_t), t in A. The assignment is injective, and CCC makes the family countable.

Therefore S is a height-omega_1 tree with countable levels, no uncountable chain and no uncountable antichain: a Souslin subtree of T. No normality, density, completeness, or extra set-theoretic axiom is imposed. This is an implication, not an unconditional existence theorem for Souslin trees.

## Lean verification

[RelationalCertificates.lean](../derived/RelationalCertificates/RelationalCertificates.lean), namespace ConePruning:
- rich_every_rank
- rich_antichains_countable
- full_height_ccc_pruning

[CI run 48450199318](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48450199318) succeeded; source blob 719cc8d33154bd58194a8c1667d781398b1886d1, archived commit 2a94699b769953b31247f3ce26b02adec90935b6. All three audited theorems depend only on propext, Classical.choice, Quot.sound.

The Lean model uses an explicit rank map onto a linear order with no maximum, predecessors at every lower rank, inherited countability of levels/chains, and an injective monotone realization with convex cones in an ordered topological space. For the book question take ranks to be ordinals below omega_1 and the realization to be the identity into the lexicographically ordered copy of T. These standard facts are the written crosswalk, not a separate formal construction of the ordinal/tree library.

## Common mechanism

Prune empty open witnesses, preserve rank by a finite local certificate, then transfer incompatible witnesses to a disjoint open family. CCC compresses that family to countably many elements. This is a cardinal compression principle, distinct from finite-intersection compactness.
