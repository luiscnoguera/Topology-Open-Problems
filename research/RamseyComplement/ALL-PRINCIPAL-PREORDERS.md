# Complete complement count for principal quasi-uniformities on infinite sets (m1502, partial)

Luis Noguera — 2026-12-14. This extends ALL-PRINCIPAL-EQUIVALENCES.md to *every* preorder on an infinite set. The original Chapter 64 Q7 asks for the spectrum over arbitrary quasi-uniformities, not just principal ones. We give the full principal case. Existence of principal complements to principal quasi-uniformities is a published result of de Jager–Künzi (2006); here the claim is an exact cardinal count. No historical priority claim.

**Theorem.** Let X be infinite, |X|=kappa, and T a preorder on X.
- If T=Delta, the number of complements of fil(T) is 1.
- If T is an equivalence with exactly one nonsingleton class A, the number is |A|^|X minus A|, and every complement is a principal equivalence.
- In every other case, the number is 2^(2^kappa).

The first two cases and equivalences with at least two nonsingleton classes were proved in ALL-PRINCIPAL-EQUIVALENCES.md. It remains to prove the third assertion when T is not symmetric.

## 1. A quotient order and a linear extension with two distinguished anchors

The equivalence x~y iff xTy and yTx gives a quotient partial order C, with c<=d iff some (equivalently all) representatives satisfy T. As T is not symmetric, choose distinct classes a<b in C. Select one anchor in every class, identifying C with the anchor set H subset X.

There is a linear extension <=_L of C in which every class strictly before a is <=a in the quotient order, and every class strictly after b is >=b in the quotient order. To construct it, split C into five successive blocks:
  {c:c<a}, {a}, C minus (down(a) union up(b)), {b}, {c:b<c}.
The first block with a is an initial ideal, the last block with b is a final upset, and they are disjoint since a<b. Order each block by a linear extension (the usual order-extension principle follows from Zorn). Concatenation extends the partial order: no relation in the original order can point from a later block to an earlier one, by the ideal/upset properties and transitivity. This proves the stated property.

In formulas below a,b also denote their chosen anchors.

## 2. A two-star principal complement

Define P0 on X by adjoining to the full diagonal precisely these star edges on H:
  (h,a) whenever a<=_L h,
  (b,h) whenever h<=_L b.
All non-diagonal edges point backwards in the linear extension between distinct classes, so P0 intersect T=Delta. P0 is transitive: the only possible composition of two non-diagonal star edges is b->h->a, whose endpoint b->a is included. In particular a has no non-diagonal outgoing edge and b no non-diagonal incoming edge.

Every x in X reaches a in at most two steps in T union P0: first move within its equivalence class to its anchor h; if h<=_L a then hTa by the chosen extension, otherwise hP0a. Likewise every y is reachable from b in at most two steps, using bTh if b<=_L h and bP0h otherwise, then moving to y within its class. The middle step aTb is available. Hence (T union P0)^5=X², with diagonal padding if needed. This proves P0 is a principal complement by the reserve lemma of ALL-PRINCIPAL-EQUIVALENCES.md.

## 3. Reserving kappa independent edges

We construct a set L of kappa edges disjoint from P0 and T such that every P0 union F for F subset L is transitive.

**Case I: |H|=kappa.** Remove a,b from H. In the remaining infinite linearly ordered set choose a vertex h0. At least one of its strict lower and upper sides has cardinal kappa, since their union with {h0} is the whole set. If the upper side has that cardinal, take L to consist of all edges h->h0 from the upper side. Otherwise take all h0->h from the lower side. Every edge points strictly backwards in L-order, has endpoints distinct from a,b, and joins distinct equivalence classes. Thus L is disjoint from P0 and T. No two L-edges compose. A non-diagonal mixed composition with P0 can only be
  b->h->k, yielding b->k because k<=_L h<=_L b,
  h->k->a, yielding h->a because a<=_L k<=_L h.
The endpoint is already in P0. Hence any subset of L can be added without breaking transitivity.

**Case II: |H|<kappa.** The set X minus H has cardinal kappa, including for singular kappa, by finite cardinal addition. Split it into Z_+ consisting of nonanchors whose class is strictly after a in <=_L, and Z_- consisting of the rest. At least one of the two sets has cardinal kappa. If Z_+ has cardinal kappa, take L={(z,a):z in Z_+}. These edges join distinct classes and point backwards, so avoid T. Their sources are not anchors, so avoid P0. There is no non-diagonal P0-edge into a source z, and no non-diagonal P0-edge out of a, so no mixed composition is possible. No two L-edges compose. If instead Z_- has cardinal kappa, take L={(b,z):z in Z_-}. These edges also avoid T, since every class of Z_- is <=_L a<_L b. There is no non-diagonal P0-edge into b and none out of a nonanchor z. Again no non-diagonal composition is possible. In both cases arbitrary subsets of L can be added to P0 transitively.

## 4. Exact cardinal conclusion

The reserve lemma applies to P0 and L. For every proper filter F on L, the transitive base {P0 union B:B in F} defines a complement of fil(T), and different filters give different complements. Since |L|=kappa there are 2^(2^kappa) such filters. This is also the universal upper bound on q(X), proving the exact count.

Thus the principal classification is complete for all infinite X. In particular the principal part of the global spectrum is exactly
  {1, 2^(2^kappa)} union {|A|^|B|: X=A disjoint union B, |A|>=2},
where the exponent expression corresponds to the single nonsingleton class (including B empty). Equivalently for infinite kappa it is {kappa^lambda: 0<=lambda<=kappa} union {2^(2^kappa)}: if |A|=kappa, all exponents occur by partitioning X; if |A|<kappa and |A|>=2, then |B|=kappa and |A|^kappa=2^kappa, already in the list. No zero count occurs for a principal quasi-uniformity, consistently with the published existence theorem.

The unresolved part of m1502 is whether nonprincipal quasi-uniformities realize cardinalities outside this principal spectrum together with zero, and if so which. This note does not claim a resolution of that unrestricted problem. The constructions above are written proofs; the Lean modules audit finite relation-composition and witness-selection kernels, not the order-extension/cardinal-count argument end to end.
