# P30 — Lindelöf Aronszajn line without a Souslin subline

**Visual proof**

- [m29 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/56cdb5471b65d49c844885f74138968b841286fa/media/proof-series/m29-visual-proof.mp4)

**Answer: affirmative in ZFC — project chain-fibre obstruction proof using published existence ingredients.** The obstruction argument below has been formally checked; the published construction is not separately formalized.

Original question: Bennett–Lutzer, *Open Problems in Topology II* (2007), Q20 (first), printed p. 6, marginal number 30. [Publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf).

## Existence (literature)

S. Todorčević, *Aronszajn Orderings*, Publ. Inst. Math. (Beograd) 57(71) (1995), 29–46, [paper](https://emis.de/ft/8656). Theorem 6 (p.34) proves the gamma property for stationary Countryman lines; Theorem 8 (p.36) constructs two such gamma Countryman lines. Each is an Aronszajn line. The gamma property implies Lindelöf: apply it to the family of finite unions of elements of any open cover (if a finite subcover already exists there is nothing to prove). The selected countable sequence of finite unions covers the space.

## Excluding Souslin suborders

An uncountable linear order C is Countryman when C² is a countable union of chains for the coordinatewise product order. This property of a chain cover is inherited by all suborders (pull back each chain along the square of the order embedding).

For any CCC linearly ordered topological space X and product-order chain A in X², put A_x={y:(x,y)∈A}. If A_x is uncountable, select a_x<b_x<c_x in A_x. Whenever x<x' are two such indices, the chain property implies c_x≤a_x'. Hence the nonempty open intervals (a_x,c_x) are pairwise disjoint. CCC implies there are only countably many indices x with uncountable A_x.

If X² is a countable union of chains A_n and X is uncountable, choose x outside the countable union of exceptional indices. Then X=⋃_n (A_n)_x is countable, a contradiction. Thus every CCC suborder of a Countryman line, with its own order topology, is countable. In particular it contains no Souslin subline.

Together these prove the original existence statement using Todorčević's examples.

## Lean verification

[RelationalCertificates.lean](../derived/RelationalCertificates/RelationalCertificates.lean), namespace ChainCompression: chain_large_fibers_countable, ccc_sigmaChains_countable, sigmaChains_suborder, no_uncountable_ccc_suborder. All four audits passed [CI 48451712296](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48451712296), exact source blob 896ecf4406589da1b5e53d45f7b644df729a48fb. Standard axioms only. The existence of the gamma Countryman lines is literature input, not a Lean existence proof. The gamma-to-Lindelöf wrapper `ChainCompression.gamma_lindelof` also passed [CI 48452236510](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48452236510); all five audited statements are in exact archived blob 3b36fc521e4fc4182f0be7ab6e7b075fb4af27f2. The published existence construction remains literature input.

## Attribution

The project's direct CCC vertical-fibre counting argument excludes Souslin suborders. Todorčević's existence theorem and the classical Countryman/Souslin incompatibility are credited prior mathematics. No priority claim. Indexed in Our solutions.
