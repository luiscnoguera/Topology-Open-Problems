# Complete complement count for principal equivalences on infinite sets (m1502, partial)

Luis Noguera — 2026-12-14. This strengthens ONE-BLOCK-COMPLEMENTS.md and the earlier two-block case in research/StoneEdgeComposition/EQUIVALENCE-COMPLEMENTS.md. Q7 asks for the spectrum across all quasi-uniformities; we now classify the number for every principal *uniformity* on an infinite set, because a reflexive symmetric transitive generator is precisely an equivalence. This does not settle Q7 for nonprincipal uniformities or general quasi-uniformities. All counts concern complements in q(X), not only uniform complements.

**Theorem.** Let X be infinite, |X|=kappa, and let T be any equivalence on X. If T is discrete, fil(T) has exactly one complement. If T has exactly one nonsingleton class A, put B=X minus A. It has exactly |A|^|B| complements, all principal equivalences (ONE-BLOCK-COMPLEMENTS.md). If T has at least two nonsingleton classes, it has exactly 2^(2^kappa) complements, all of which need not be uniform; the constructed family consists of transitive quasi-uniformities.

## 1. A reusable reserve lemma

Let P0 be a preorder with P0 intersect T=Delta and such that every ordered pair lies in (T union P0)^m for one fixed finite m. Suppose L is a set of kappa off-diagonal pairs disjoint from P0 such that for every C subset L the relation P0 union C is transitive and disjoint from T off the diagonal. Then every proper filter F on L gives a complement of fil(T) with base {P0 union C:C in F}. Indeed these reflexive transitive relations form a directed base, and their intersection with T is Delta. Every common lower bound W contains T union P0 in every entourage, because it is coarser than both filters. For any R in W choose S in W with S^m subset R by repeated square roots and reflexivity. Then R=X², proving the meet is indiscrete. Restriction of the filter to L recovers F; therefore the complements are distinct. There are 2^(2^kappa) proper filters on L, matching the universal upper bound on filters on X². This argument uses no regularity assumption on kappa.

## 2. If the union of nonsingleton blocks has cardinal kappa

Choose one anchor from every T-class, including singleton classes, and let H be the anchor set. Define P0=Delta union H². It is a preorder, disjoint from T off Delta, and every ordered pair connects in three steps: move inside the source T-class to its anchor, use H², then move inside the target class.

Let E be the nonanchor vertices in nonsingleton classes. Its cardinal is kappa: for each nonsingleton block one can choose a nonanchor representative, and the number of removed anchors is at most |E|; hence the union of nonsingleton blocks has cardinal at most 2|E|. Choose one nonsingleton class and partition E into the nonanchors E_L of that class and E_R of all other nonsingleton classes. Both sets are nonempty, and their union has cardinal kappa. Thus L=E_L×E_R has cardinal kappa. It is disjoint from T, since its endpoints are in different classes. No two L-edges compose, and no L-edge composes with a non-diagonal P0-edge, since E is disjoint from H. Therefore P0 union C is transitive for every C subset L. The reserve lemma applies.

## 3. If the singleton set B has cardinal kappa

This covers the remaining case because X is the union of the singleton set and the union of nonsingleton blocks; at least one has cardinal kappa. Choose two distinct nonsingleton T-classes A1,A2 and two distinct points a0,a1 in A1 and b0,b1 in A2. Choose an anchor from every nonsingleton class, taking a1 and b1 in the two special classes; denote the anchor set by H. Now H is disjoint from B and from {a0,b0}.

Define the preorder
  P0=Delta union H² union ({a0}×B) union (B×{b0}) union {(a0,b0)}.
The H-part is an equivalence on H. The other non-diagonal part is disjoint from H, and its only possible composition of non-diagonal edges is a0->b->b0, whose endpoint is included. All non-diagonal edges lie between distinct T-classes. Thus P0 is transitive and P0 intersect T=Delta.

Every ordered pair connects in at most seven edges of T union P0 (a uniform bound independent of cardinality):
- Between nonsingleton classes, use their anchors in three edges.
- From a singleton b to any nonsingleton x, take b->b0, b0 T b1, b1 P0 anchor(x), anchor(x) T x (four edges).
- From any nonsingleton x to a singleton c, use x T anchor(x), anchor(x) P0 a1, a1 T a0, a0 P0 c (four edges).
- From b in B to c in B, use b P0 b0, b0 T b1, b1 P0 a1, a1 T a0, a0 P0 c (five edges).
Reflexivity permits padding to the common bound seven; in fact five suffices.

Split B into disjoint sets B_L,B_R each of cardinal kappa. Reserve L=B_L×B_R. Since these vertices are distinct singleton classes, L is disjoint from T and P0. No two L-edges compose. A non-diagonal mixed composition with P0 can only be a0->b->c (yielding a0->c, already in P0) or b->c->b0 (yielding b->b0, already in P0). The H part has no incident endpoints in B. Hence P0 union C is transitive for every C subset L. Apply the reserve lemma.

This completes the classification for principal equivalences on every infinite ground set. The two cases require two nonsingleton blocks, because in the second construction the distinct anchors a0,a1 and b0,b1 avoid forced edges inside a T-block. The earlier single-block theorem shows the condition cannot be dropped. This is an exact partial answer to Q7, not a full classification of its global spectrum. The constructions are written proofs; the selection/matching audit verifies only its stated abstract lemmas, not this whole classification.
