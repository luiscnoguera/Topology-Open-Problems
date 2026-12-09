# First research direction: witnesses and obstruction ranks

P1002 and P1003 are a particularly useful solved pair, since they share the exact coarse-geometric invariant behind P1004. The other resolved problems use different structures (group actions, filters, ideals); no universal equivalence between all of them is claimed.

## Definitions

For a metric space X, a finite increasing sequence of positive integral scales s=(r_1,...,r_k) is feasible if there are k families of subsets covering X, with each family uniformly bounded in diameter and its distinct members separated by distance greater than r_i. Bounds may depend on the scales and the family, but not on individual members. Write W_X(s) for feasibility.

Define the obstruction tree T_X to contain the strictly increasing finite sequences for which W_X(s) fails, plus the empty root. This is a standard kind of covering-tree representation, related to the work of Radul and Satkiewicz, not a priority claim.

## Elementary equivalence

If a prefix is feasible, extend its covering by empty families; hence all extensions are feasible. Thus T_X is prefix closed. For each arbitrary sequence of positive real scales, choose a strictly increasing sequence of positive integers dominating it term by term. A witness at the larger scales is also a witness at the original scales.

Therefore X has asymptotic property C if and only if T_X has no infinite branch. Forward: any increasing integer sequence has a feasible prefix, so cannot define an infinite branch. Backward: if an arbitrary real sequence had no feasible prefix, its dominating integer sequence could not have a feasible prefix either, producing an infinite branch. This includes the empty-space case with the root adjoined.

The well-founded tree is countable (its nodes are finite integer sequences), hence its usual well-founded rank is a countable ordinal. This qualitative equivalence is established by the argument above; the exact equality or shift between this particular tree rank and Radul's trasdim must be proved with the original convention. Satkiewicz's [three equivalent definitions](https://arxiv.org/abs/1310.1258) are essential prior art.

## Transfer and the remaining question

- P1002 supplies examples at every countable trasdim ordinal (Wu–Zhu–Radul). Use them as calibration examples; a uniform finite numerical invariant cannot distinguish all ordinal levels.
- P1003 establishes qualitative product preservation (Bell–Nagórko, Theorem 1.1). Its fibering and decomposition lemmas suggest a way to construct product covering witnesses, not merely to reason about a scalar dimension.
- P1004 asks for a countable ordinal bound on trasdim(X×Y) uniform over both factors at a fixed countable rank bound. Qualitative well-foundedness for each product does not alone imply this uniformity.

Proposed task: construct an explicit rank-controlled transformation from the two input obstruction trees to a well-founded tree dominating the product obstructions. Prove that it preserves the exact rank convention and that the bound depends only on the two input rank bounds, not the underlying spaces. Check Satkiewicz's product proof and subsequent quantitative dimension papers first; P1004 is not yet confirmed open.

A candidate strategy is to organize the successive covering choices in the product proof as a tree of finite schedules, with an ordinal-valued decreasing measure for unfinished obligations. The proof must control branching and the ranks of residual subtrees uniformly. This is a research proposal, not a theorem. The first Lean milestone should formalize prefix closure and the no-branch equivalence, then identify the rank used by trasdim.

## Other clusters to compare later

Neighborhood assignments and selection principles: D-spaces, Menger property and covering games. Filters and ideals: Malykhin, convergence in compacta and the Efimov problem. Equivariant extensions: P995 and group actions. Study the exact preservation theorems within each cluster before seeking a common abstraction.

Sources: [Lviv chapter](https://www.academia.edu/121845275/Problems_from_the_Lviv_topological_seminar); [Bell–Nagórko 2018](https://doi.org/10.2140/agt.2018.18.221); [Wu–Zhu–Radul 2022](https://doi.org/10.1016/j.topol.2022.108135); [Satkiewicz 2013](https://arxiv.org/abs/1310.1258).

## Follow-up: explicit candidate ordinal bound

The proposed task above now has a [written candidate proof](p1004-ordinal-product-bound.md). Satkiewicz's Sections 1.1–1.2 already establish the rank comparison, and his Theorem 7 supplies the consecutive-block construction. The follow-up makes the ordinal descent quantitative. See also [alternative abstractions and counterexamples](alternative-abstractions.md). The literature status and scientific priority of P1004 remain under investigation.

## Follow-up (2026-12-09)

The exact root-rank normalization, a rectangular-cover composition lemma and an ordinal-decreasing block scheduler are developed in [P1004-block-rank.md](P1004-block-rank.md). The argument gives a candidate explicit uniform bound, not just a research proposal. Satkiewicz already introduced the increasing obstruction tree and the successive-block mechanism in his 2013 preprint (Sections 1.2 and 2.2). Our candidate quantifies that mechanism; priority and formal verification are pending.

## Research update — 2026-12-09

The [candidate quantitative product proof](P1004-ordinal-product-bound.md) now gives a root-rank comparison without a successor shift, a consecutive-block cover construction, and a decreasing ordinal potential. It proves the proposed bound (alpha+1)·beta+alpha under the stated definitions. It also compares the tree, hereditary-family and game formulations. The finite abstraction audit enumerates 27,889 pairs of rooted hereditary families on four scales; see [results](../experiments/block-rank-results.json). External status, independent review and Lean formalization remain pending.
