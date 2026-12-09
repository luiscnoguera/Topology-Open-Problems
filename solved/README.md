# Established solutions — first batch

This directory distinguishes established external solutions from internally reviewed, Lean-verified resolutions. External results below have not necessarily been reproduced in Lean. Formal verification is distinct from independent peer review and scientific priority.

## P995 — equivariant compactification of the rationals

**Resolved negatively.** Jan van Mill, *On the G-compactifications of the rational numbers*, Monatshefte für Mathematik 157 (2009), 257–266; published online 13 August 2008. [DOI](https://doi.org/10.1007/s00605-008-0024-8).

The author's abstract explicitly identifies P995 and gives a one-dimensional Polish group with a transitive action on the rational numbers whose unique equivariant compactification is the Hilbert cube. The paper relates sufficiently homogeneous compact metric spaces to equivariant compactifications. Reusable concepts: dense embeddings, group actions, orbit structure, universal compactifications and homogeneity. Verify the exact original hypotheses from the book before formalizing.

## P1002 — transfinite asymptotic dimension realization

**Resolved positively.** Yan Wu, Jingming Zhu and Taras Radul, *On metric spaces with given transfinite asymptotic dimensions*, Topology and its Applications (2022), article 108135. [DOI](https://doi.org/10.1016/j.topol.2022.108135), [preprint](https://arxiv.org/abs/2007.07416).

The theorem constructs metric spaces realizing each countable ordinal simultaneously in the two dimension invariants trasdim and coasdim. This matches the realization request in the Lviv chapter. Reusable concepts: ordinal-indexed construction, large-scale disjoint covers, complementary-finite asymptotic dimension, transfinite induction. The full proof and exact rank conventions remain to be reconstructed.

## P1003 — product stability of asymptotic property C

**Resolved positively.** Gregory Copeland Bell and Andrzej Nagórko, *On the stability of asymptotic property C for products and some group extensions*, Algebraic & Geometric Topology 18 (2018), 221–245. [DOI](https://doi.org/10.2140/agt.2018.18.221), [paper](https://msp.org/agt/2018/18-1/agt-v18-n1-p07-p.pdf).

Theorem 1.1 proves preservation under products of metric spaces. The paper explicitly connects the question to Pearl's collection, and distinguishes coarse property C from ordinary topological property C. It gives a fibering lemma with uniform coarse-fiber hypotheses and a decomposition lemma. Its acknowledgments record independent work by Davila. Satkiewicz's 2013 preprint also proves a product theorem using alternative descriptions: [arXiv:1310.1258](https://arxiv.org/abs/1310.1258). Do not assign priority without comparing dates and precise formulations.

## C23-MALYKHIN — independence

Michael Hrušák and Ulises Ariet Ramos-García, *Malykhin's problem*, Advances in Mathematics 262 (2014), 193–212. [DOI](https://doi.org/10.1016/j.aim.2014.05.009). Their consistency result rules out separable nonmetrizable Fréchet groups in a suitable model; consistent examples in other models yield independence. See also [Invariant Ideal Axiom (2022)](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/invariant-ideal-axiom/2476CB7A112975F78C2CB2355600D2C0) for explicit confirmation of independence.

Reusable concepts: filters and ideals, convergence at a group identity, first countability, forcing and model dependence. A formal proof would have to expose extra axioms and consistency assumptions rather than silently assuming them.

## Related established results awaiting exact book crosswalk

Hrušák, van Mill, Ramos-García and Shelah, *Countably compact groups without non-trivial convergent sequences*, Transactions of the AMS 374 (2021), 1277–1296. [DOI](https://doi.org/10.1090/TRAN/8222), [preprint](https://arxiv.org/abs/2006.12675). They solve van Douwen's existence problem in ZFC and obtain two countably compact groups with non-countably-compact product, settling Comfort's question. These are highly relevant to chapters 40–41 and the convergence cluster, but not counted as book entries until exact problem matching.

## Preliminary announcement — not a settled entry

Boaz Tsaban, *A solution of the D-space Problem*, [arXiv:2609.08039](https://arxiv.org/abs/2609.08039), 7 September 2026. Theorem 1.1 claims a regular hereditarily Lindelöf non-D space of size aleph-one under Jensen's diamond. The abstract and introduction specify the limited independence conclusion at that cardinality and leave the consistency of the universal hereditary assertion open. The author labels the manuscript preliminary and states independent human checking is not yet confirmed. Keep this in the provisional queue; do not elevate it to a published ZFC solution.

## P1004 — uniform ordinal product bound

**Resolved affirmatively in the project's formal model; independently published status and priority unverified.** [Complete mathematical proof](P1004/README.md), [archived Lean formalization](P1004/P1004.lean), [successful main CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183). The uniform function is F(xi)=(xi+1)*xi+xi. Reusable structures: hereditary obstructions, scale domination, block certificates and ordinal budgets.

## Verified derived results (not additional solved book problems)

[Derived theorem archive](derived/README.md): quantitative finite union bound, quantitative fibering under uniform fiber-rank hypotheses, sigma-compact D-space theorem and partial Efimov equivalences. These are complete theorems at their stated scope, not resolutions of the general optimal-union, D-space or Efimov questions.
