# m1452, m1454 and m1455 — ambient transport of Hausdorff dimension

Complete written affirmative candidates, with published geometric-topology inputs credited; no priority claim. Chapter 62 draft p.671, Q11 first clause, Q12 and Q13 first clause. [Book](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=681). Do not count m1453 or m1456 from these examples alone.

## Published inputs

1. Every wild Cantor set K in R³ has embedding dimension dem K=1; every set has dem K≤dim_H K. Väisälä's realization theorem supplies an ambient homeomorphism reducing Hausdorff dimension to dem K. See Rushing, *Hausdorff dimension of wild fractals*, Trans. AMS 334 (1992), 597–613, p.599, https://doi.org/10.1090/S0002-9947-1992-1162104-8 ; Frolkina, *A new simple family of Cantor sets in R³ all of whose projections are one-dimensional*, https://arxiv.org/abs/2212.02372 , proof of Corollary 3.6 and the parenthetical conclusion on p.10. Rushing also gives tame Cantor sets in R³ of every Hausdorff dimension from 0 to 3 (example at end of §2).
2. Garity–Repovš–Wright, *Simply connected open 3-manifolds with rigid genus one ends*, https://arxiv.org/abs/1411.3514 , Theorem 4.2 and proof of Theorem 5.1: a rigid wild Cantor set of genus one in R³ (m1446 and m1447).
3. Fletcher–Stoertz, *Genus 2 Cantor sets*, https://arxiv.org/abs/2009.12427 : a Cantor set of global genus 2 in R³. Both global and local genus are invariants under ambient homeomorphisms by transporting defining sequences.

## Ambient invariance and minimal dimension (m1454)

For an ambient homeomorphism h, a self-homeomorphism g stabilizing h(K) conjugates via h^{-1}gh to one stabilizing K. Hence if K is rigid then g fixes h(K) pointwise. Rigidity is preserved in either direction. Every tame Cantor set is nonrigid: conjugate the reflection of the standard middle-thirds Cantor set, extended to R³ by reflecting the first coordinate. Consequently every rigid Cantor set in R³ is wild and has Hausdorff dimension at least 1. Apply input 1 to the rigid example from input 2. The ambient image is rigid and has dimension exactly 1. This answers m1454, including the minimum (not merely an infimum). Across ambient dimensions n≥3, the lower bound n−2 for wild Cantor sets from Rushing also makes 1 the global minimum. In dimensions 1 and 2 all Cantor embeddings are tame, so there is no lower-dimensional rigid exception.

## A tame subcarrier increases the dimension (m1452)

Every Cantor set K in R³ contains a tame Cantor subset T. Here is a direct construction. Start with a closed round ball containing a point of K in its interior. Within its interior choose two distinct K-points, using perfectness of K, and small pairwise disjoint closed round balls centered at them. Repeat inside each ball with radii giving diameter at most 2^{-n} at stage n. The intersections of the nested finite unions of balls form T: each infinite binary path has a unique limit by nested compactness and shrinking diameters; each limit belongs to K since its successive centers lie in the closed K; distinct paths lie in disjoint balls; the map from binary sequences is continuous, bijective, hence a homeomorphism onto T. These round-ball stages form a defining sequence by disjoint 3-cells, the classical tameness criterion. Equivalently, the standard nested-ball matching construction transports T onto the usual linear ternary Cantor set by an ambient homeomorphism. Both T and a tame Cantor set D of Hausdorff dimension 3 (input 1) are therefore ambiently equivalent.

Take the rigid K of dimension 1 supplied above, and transport its tame subcarrier T onto D by h. Then D⊆h(K), so 3=dim_H D≤dim_H h(K)≤3. Thus h(K) is rigid of dimension 3 while K is rigid of dimension 1. Indeed they are in the same ambient equivalence class. No assertion that rigidity requires a particular intermediate dimension, nor that all intermediate dimensions in this ambient class have been realized, is needed. This answers m1452.

If the word 'two' is interpreted as requiring inequivalent embeddings (not required by the draft), choose two inequivalent rigid generalized BW examples from Theorem 4.4 of input 2, put one in dimension 1 and the other in dimension 3 using the same constructions. They stay inequivalent. Thus even that stronger interpretation holds.

## Different genera, same dimension (m1455)

Take the genus-one wild example of input 2 and genus-two wild example of input 3. Apply input 1 separately to each; their global genera remain distinct and both Hausdorff dimensions become 1. This establishes m1455 even for two wild sets. The same argument shows any two wild Cantor sets in R³ can independently be put in dimension 1 by ambient homeomorphisms, whatever their genera. Thus genus is not determined by Hausdorff dimension. For m1456 the full relationship, including any further restrictions on the realizable spectrum within an individual ambient class, has not been classified here. For m1453 we show both a rigid example and a nonrigid tame Cantor set of dimension 1 (input 1), but do not count the open-ended second question as completely answered.

## Audit boundary

The written proof invokes the classical geometric-topology existence, realization and tameness theorems, not formalizations of them. Lean checks ambient rigidity conjugacy, dimension monotonicity of the transported subcarrier, and transport of an invariant to equal-dimension examples. The detector uses the focused dimension-monotonicity rule and independently replays the returned term. The search did not locate an explicit published answer to these three book marginals, but the construction is a credited deduction using known theorems. No priority claim.
