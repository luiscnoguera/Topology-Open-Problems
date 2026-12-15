# Recovering covering properties from a clopen partition

Research program: Luis Noguera. Chapter 13, Questions 1–4, 6–7, marginals m325, m326, m327, m328, m330, m331; original draft PDF p. 140 (one-based). Book: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=140 .

## Scope and external input

Use the existence theorem of Boaz Tsaban, *A consistent solution of the D-space problem*, arXiv:2609.08039 (September 2026), https://arxiv.org/abs/2609.08039 . The initial version used diamond; the later CH construction is documented with external Lean proofs at https://topologybyexample.com/lean/Spaces/TsabanDSpace/Construction.html and https://topologybyexample.com/lean/OpenProblems/Solutions/TsabanDSpace.html . In particular the external declaration Tsaban.exists_hereditarilyLindelof_not_vanDouwenDSpace_of_ch supplies a zero-dimensional, Hausdorff, hereditarily Lindelöf non-D-space X under CH. Tsaban and the Topology by Example contributors receive credit for the construction and its formalization. The early preprint explicitly warned that it awaited independent review; we rely on the later external construction as documented, not on an alleged new proof of CH or an independently replayed full external library. A previous Hausdorff-only example under diamond was published by Soukup and Szeptycki, arXiv:1106.5116.

Project contribution: an explicit shared transfer from the clopen partition and hereditary extent calculation to the exact questions. No novelty claim. CH implies five negative universal statements and a positive existence statement. This does not prove their independence as unrestricted assertions, nor existence of this example in ZFC alone.

## 1. A single cover decoder

Let Y be any subspace of X. It has a clopen base (by restriction) and is Lindelöf (by hereditary Lindelöfness). Given an arbitrary open cover of Y, choose for each y a clopen neighborhood contained in one member of the cover. Retain a countable subcover of these clopen neighborhoods, indexed as C_0,C_1,... (finite covers can be padded by empty sets). Put

    B_n = C_n minus (C_0 union ... union C_(n-1)).

Each B_n is clopen because only a finite union of clopen sets is removed. They are pairwise disjoint, and their union is Y: for each y take the least n with y in C_n. Also B_n is contained in C_n, which is contained in one of the original cover members. Discard empty cells.

Every point belongs to exactly one resulting cell, an open neighborhood meeting no other cell, so the family is locally finite and discrete. It is at once an open locally finite refinement, a point-finite open refinement, a discrete closed refinement, and a disjoint open refinement. For weak theta-refinability use the same partition at every integer stage: each stage covers and has multiplicity one. Thus the same witness is hereditarily paracompact, metacompact, subparacompact, screenable, countably metacompact, and weakly theta-refinable. Because X is a zero-dimensional Hausdorff subspace of a Cantor cube, it is Tychonoff. No separation property is inferred merely from Lindelöfness.

The invariant is the union of the cover, retained exactly, while all overlaps are removed with only one countable order. It is the countable, clopen version of the project's overlap-elimination method; it does not generalize to arbitrary uncountable well-ordered clopen covers.

## 2. Hereditary equality of cardinal invariants

For every subspace Y of X, Lindelöfness gives l(Y)=aleph_0 with the customary infinite-cardinal convention. Every closed discrete D in Y is countable: it is a closed subspace of a Lindelöf space and, as a discrete space, can be Lindelöf only if countable (the singleton cover). Hence e(Y) ≤ aleph_0. For infinite Y the extent is at least aleph_0, since arbitrarily large finite subsets of a T1 space are closed discrete. For finite Y the conventional normalization to an infinite cardinal yields the same equality; without that convention the literal all-subspaces premise is vacuous for nonempty spaces and must not be confused with the intended question. Thus l(Y)=e(Y) for all Y, under the standard convention of infinite cardinal functions.

## 3. Exact transfers

| Marginal | Deduction |
|---|---|
| m325 | CH refutes the universal implication even for zero-dimensional hereditarily Lindelöf regular spaces. |
| m326 | CH refutes paracompact implies D, using the locally finite open partition. |
| m327 | CH yields a single non-D witness that is both metacompact and subparacompact. Unconditional ZFC existence is not proved. |
| m328 | CH refutes the implication even with Tychonoff separation, countable metacompactness, and the given weak theta-refinability definition. |
| m330 | CH refutes the screenable Tychonoff implication, since the partition is already disjoint and open. |
| m331 | CH refutes the implication from hereditary equality of l and e, by Section 2. |

In all cases the failure of D is the same external witness, not a new failure proved independently for each property. The project does not attribute the published example to itself. The five universal implications cannot be ZFC theorems if ZFC is consistent. No assertion of a model where the unrestricted implications hold.

## 4. Boundaries

m329 asks about countably metacompact sigma-metrizable spaces. No sigma-metrizability proof for this X is given. m332 involves a Lindelöf function space, not just a Lindelöf space. m333 has a published Hausdorff counterexample under diamond (Soukup–Szeptycki, Fundamenta Mathematicae 220 (2013), 129–137, https://doi.org/10.4064/fm220-2-3), but the stronger regular/Tychonoff versions are not settled by that result alone. No count for these three. We do not claim a ZFC existential solution to m327.

## 5. Local Lean scope

ClopenPartitionCore.lean isolates the finite initial unions, refinement, disjointness, coverage, clopenness and coordinate omission. It does not formalize Lindelöf selection, the cardinal arithmetic argument, CH, the transfinite construction, or the full D-space assertions. External proof documentation is linked separately. Local audit status must be checked against the exact commit before integration.
