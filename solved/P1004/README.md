# P1004 — affirmative uniform ordinal bound

**Visual proof**

- [m1396 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/44b026ba30af4d3ece649f6e033cb5f0367049f6/media/proof-series/m1396-visual-proof.mp4)

**Status:** internally reviewed mathematical proof and Lean-verified resolution; independent expert review remain pending. No optimality claim. Verified in main at commit c214701fcd307a74f8901e9417d4be1a4a528d13, [CI 48366703183](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183).

## Statement

Question 1004 in Banakh et al., [Problems from the Lviv topological seminar](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar), asks for F: omega_1 -> omega_1 such that trasdim(X), trasdim(Y) <= xi implies trasdim(X x Y) <= F(xi).

We prove, for alpha=trasdim(X), beta=trasdim(Y) countable, with the maximum metric,

    trasdim(X x Y) <= (beta+1)*alpha+beta.

Consequently F(xi)=(xi+1)*xi+xi suffices. All operations are ordinal. Swapping factors gives the alternative bound (alpha+1)*beta+alpha.

## Proof

1. **Obstructions.** Good_X(s) means a finite set s of natural scales admits uniformly bounded families covering X, one family per scale r, with pairwise distances >= r within that family. Empty families are allowed; finiteness gives a common bound. Good is upward closed under inclusion and pulling a cover back along any scale-increasing map yields a cover at the smaller scales.

2. **Exact rank.** On finite sets put t <_X s when t=s union {r}, r not in s, and t is not Good_X. Residual obstructions at s are the nonempty finite t disjoint from s for which s union t is bad. Such a residual is nonempty iff it contains a singleton, by heredity. At ordinal zero the residual must be empty; at positive ordinal p each singleton derivative must admit a strictly smaller bound. Induction on accessibility and on ordinal budgets identifies this recursion with the root rank (supremum of child ranks plus one). The ordinary Radul definition and this recursion thus have no successor shift. Restricting to positive scales does not change the rank: shift all scales by one for the comparison in one direction and include positive scales in the other.

3. **Increasing scales.** Restrict the obstruction relation to appending a new maximum. For any arbitrary insertion of r into s and any dominating image t of s, extend the existing scale map by sending r to max(r, max(t)+1). The image is a new-maximum extension, remains an obstruction by step 1, and dominates the source. This relational simulation bounds the unrestricted root rank by the restricted one; inclusion gives the converse.

4. **Blocks.** Process increasing scales of a potential product obstruction. Close a block of scales the instant it is Good_Y, retaining its endpoint k. The set e of completed endpoints is a finite set of scales for X. The unfinished block is u. If e becomes Good_X, choose its cover and a Y-cover at each completed block B_k. For scale r in B_k form rectangles U x V with U in the X-family at k and V in the Y-family at r. Since k>=r, different rectangles are r-separated in the maximum metric and their diameters have a common bound. Every (x,y) belongs to one of them: choose k and U covering x and then r and V covering y. Blocks are disjoint in scale indices; unused scales get empty families. This contradicts product infeasibility.

5. **Ordinal descent.** Write rho_X(e), rho_Y(u) for the ranks in the factor obstruction relations, including the empty roots. Label a state by (beta+1)*rho_X(e)+rho_Y(u). On a new obstruction scale, either the unfinished block stays bad and its rank decreases, or it becomes good, the endpoint set extends to a bad set (by step 4) and its rank decreases while the unfinished block resets. In the reset case x'<x implies
   (beta+1)*x'+beta < (beta+1)*(x'+1) <= (beta+1)*x <= (beta+1)*x+y.
   In both cases the label strictly decreases. Well-founded induction on the label bounds the rank at every state by its label, without assuming well-foundedness of the product. The initial label is (beta+1)*alpha+beta. Step 3 then transfers the estimate to the unrestricted relation.

6. **Uniformity.** Ordinal addition and multiplication are monotone (weakly in both arguments); alpha,beta<=xi gives F(xi). A sum or product of countable ordinals is countable. This proves the requested function has codomain omega_1.

## Formal certificate

- [Canonical Lean module](P1004.lean). Git blob: 6b4f0ad3e25979218cdfa5a2e00c8e81b2994953. The Lake target remains `P1004`.
- [Definition crosswalk and reproduction](verification.md).
- Main CI audited 21 theorems including P1004_original, P1004_positive and P1004_uniform. All reported only propext, Classical.choice and Quot.sound, without sorryAx. The auxiliary finite regression suites passed (381116 strict transitions in the largest audit).
- Reproduce from repository root: lake update; lake exe cache get; lake env lean -DwarningAsError=true solved/P1004/P1004.lean.

## Transfer and scientific limits

P1002 supplies realization examples of all countable ranks. P1003 and Satkiewicz's prior product proof supply the qualitative cover/block construction. The quantitative rank budget is the reusable extraction; see [Satkiewicz 2013](https://arxiv.org/abs/1310.1258), [Bell–Nagórko 2018](https://doi.org/10.2140/agt.2018.18.221) and [Wu–Zhu–Radul 2022](https://doi.org/10.1016/j.topol.2022.108135). This archive is the project's formal resolution, not a claim of peer-reviewed publication or sharpness. Earlier candidate documents are historical.

## Archived material

[Verification report](verification.md) · [Historical proof notes](notes/) · [Experiments](https://github.com/luiscnoguera/Topology-Open-Problems/tree/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P1004/experiments) · [Regression tests](https://github.com/luiscnoguera/Topology-Open-Problems/tree/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P1004/tests). Experimental scripts and regression tests run from the archive checkout.
