# m1161 · Independent families with infinitely many prescribed witnesses

**Visual proof**

- [m1161: Independent branches in a Boolean algebra](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/2b664eb68e37e522c296e05aee1608ddf2f33683/media/proof-series/m1161-visual-proof.mp4)


Luis Noguera · [Chapter 52 Q11, p. 572](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=582). Can an infinite Boolean algebra with subsequential completeness consistently have no independent family of size continuum?

**No in ZFC.** The chapter works with infinite compacta and the paragraph immediately preceding Q11 already assumes the uncountable independence conclusion. If finite algebras were admitted they would satisfy the sequence condition vacuously and give a trivial affirmative answer to that different reading.

The published answer is [Koszmider–Shelah, Theorem 1.4](https://arxiv.org/abs/1209.0177), even under weaker separation hypotheses. We use their branch pattern. Our argument starts with any prescribed countably infinite disjoint sequence of nonzero elements d_n and ensures that **every finite signed pattern contains infinitely many whole d_n**. It avoids first finding a free subalgebra or using a quotient presentation.

## Splitting on the prescribed sequence

Such a sequence exists in every infinite Boolean algebra: take distinct atoms if there are infinitely many, otherwise split the nonzero atomless remainder recursively. For any infinite index set M contained in ω split M into two infinite pieces. Apply subsequential completeness to the first piece to obtain a join b of infinitely many of its d_n. Every d_j in the second piece lies below the complement of b since its own complement bounds the joinands.

To split finitely many pairwise disjoint cells each containing infinitely many whole d_n, perform this operation separately inside each cell on its indices. Each resulting join lies below that cell. Their finite union splits all the cells simultaneously. Starting at one and iterating gives elements g_s indexed by finite binary strings in any enumeration. Every finite signed pattern of distinct g_s contains infinitely many whole d_n by the maintained cell invariant.

## Branch coding

Put a_s equal to g_s intersected with the complements of g_t for every proper prefix t of s. Comparable distinct strings give disjoint elements. For pairwise incomparable strings, the meet of their a_s still contains infinitely many whole d_n: the positive and negative generator lists do not conflict.

For each infinite binary branch x apply subsequential completeness to the a_s on its path. Let b_x be the join over an infinite set of lengths, chosen inside the even lengths. This leaves all odd lengths unused. Given finitely many distinct branches with assigned signs, pick on each a prefix beyond their mutual divergence, from the selected lengths for a positive sign and from odd lengths for a negative sign. In the latter case a_s is disjoint from the join since its complement bounds every joinand. The chosen prefixes are incomparable. Their meet supplies infinitely many d_n under the required signed pattern. This proves independence and injectivity simultaneously.

[Lean scope](../../research/Compact-trace-audit.md) covers the join bound and pairwise disjointness step only. No priority claim.
