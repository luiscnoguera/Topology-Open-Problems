# m188 · A hyperspace and countable obstruction criterion

**Visual proof**

- [m188: Compact avoidance and the upper Fell hyperspace](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/1dbc0b7b322a9005823571d72a7c15de49970c23/media/proof-series/m188-visual-proof.mp4)


Luis Noguera · [Chapter 8 Problem 9, p. 73](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=83). Characterize noncompact locally compact Hausdorff X for which ONE has no winning strategy in G₁(Ω*∞,Ω*∞). A family of nonempty compact sets is compact-avoiding when every compact set misses a member.

## Statement

Let H be the nonempty compact subsets of X with the upper Fell topology having basic opens M(C) = {K : K ∩ C = ∅} for compact C, allowing C empty. These form a base since finite unions of compacta are compact. The following are equivalent:

1. ONE has no winning strategy in the book game.
2. H is Rothberger.
3. Every positive finite power of H is Rothberger.
4. H is Lindelöf and the following countable incidence obstruction never occurs. Label each position (n,j) of an integer matrix by a nonempty compact C(n,j). For each K in H put I_n(K) = {j : C(n,j) meets K}. Require every I_n(K) to be proper. The forbidden obstruction is that the boxes ∏_n I_n(K), K in H, cover Baire space ω^ω.

In particular, if H is Lindelöf and the inclusion order of compact subsets of X has cofinality below cov(M), ONE has no winning strategy. Indeed each box is closed nowhere dense by restricting a fresh coordinate, and a cofinal family of K suffices to cover the union of all boxes. Here cov(M) is the least size of a meager cover of Baire space.

## Proof

By [Scheepers, Theorem 19, p. 72](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=82), (1) is equivalent to the single-selection property for sequences of compact-avoiding families. Their miss sets are precisely basic covers with nonempty labels. For arbitrary open covers of H refine to basic ones, taking a whole-space choice immediately if available. This proves (1) iff (2).

For (2) to (3), fix k ≥ 1 and open covers of H^k. At each diagonal point (K,…,K) choose a basic rectangle inside a cover member and take the union C of the k compact labels. The box M(C)^k still contains the point and lies inside that member. In each row these M(C) cover H. Make Rothberger choices there and return the corresponding original members. For a tuple (K₁,…,K_k), its compact union belongs to some chosen M(C), so the tuple belongs to the corresponding box. The converse uses k = 1. This diagonal argument does not rely on general productivity of Rothberger spaces.

Finally (2) implies Lindelöfness by repeated covers. For a matrix as in (4), row n of miss sets covers H. A choice function avoids every box exactly when its selected miss sets cover H. Conversely under Lindelöfness refine arbitrary covers to countable basic covers, removing the trivial whole-space case. Enumerate with repetitions and apply (4). This proves both directions and the cardinal consequence above.

The hyperspace, diagonal and box arguments are project work using the published game equivalence. [Lean scope](../../research/Compact-trace-audit.md) covers the finite simultaneous avoidance step. No priority claim.
