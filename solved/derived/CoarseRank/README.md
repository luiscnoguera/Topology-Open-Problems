# Coarse rank monotonicity and invariance

A reconstruction of coarse invariance through the P1004 obstruction calculus; not an additional solved numbered problem or a priority claim. See [Satkiewicz, Transfinite Asymptotic Dimension](https://arxiv.org/abs/1310.1258).

## Statement

For metric spaces X,Y, a controlled map f:X->Y satisfies two uniform pair-distance controls: for every real R there is C such that d_X(x,y)<=R implies d_Y(fx,fy)<=C, and for every real R there is C such that d_Y(fx,fy)<=R implies d_X(x,y)<=C. Then for every ordinal alpha, RadulLE Y empty alpha implies RadulLE X empty alpha. This gives monotonicity of ordinal-valued trasdim and preservation of well-foundedness. Coarse quasi-inverses give both implications and hence equality of all ordinal upper bounds, including the distinction between ordinal-valued and non-ordinal dimension.

## Proof

Choose natural thresholds q(r) exceeding the forward control bound at scale r. Recursively let c(0)=q(0), c(r+1)=max(q(r+1),c(r)+1). The strict monotonicity ensures c is injective. If Y admits a Good certificate at c[s], pull each covering member at c(r) back along f. The reverse distance control preserves uniform boundedness, and the contrapositive of the forward control gives r-separation. Coverage is preserved. Thus a bad set s maps to a bad set c[s]; inserting a fresh scale inserts a fresh image because c is injective. The P1004 rank simulation gives the required ordinal comparison, with no assumption that the source obstruction tree is well founded.

For two bornologous maps f,g with gf at uniformly bounded distance E from the identity, the reverse control of f follows by applying the forward control of g and using the triangle inequality twice (cost 2E). The other composite supplies the reverse control of g. Hence the two comparisons yield coarse invariance.

## Verification

[CoarseRank.lean](CoarseRank.lean) · [CI 48380575181](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380575181), commit 0485a516374b7e506f57106f3f3c97ee6359900e. Audited good_preimage, coarse_rank_le and coarse_equivalence_radul; all depend only on propext, Classical.choice, Quot.sound. No sorryAx. Reproduce using lake build P1004 followed by lake env lean -DwarningAsError=true solved/derived/CoarseRank/CoarseRank.lean.
