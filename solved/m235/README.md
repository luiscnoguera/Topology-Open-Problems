# m235 — Fσ heredity of S1(Γ,Ω)

**Visual proof**

- [m235: One selection per row by closed-layer padding](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/1dbc0b7b322a9005823571d72a7c15de49970c23/media/proof-series/m235-visual-proof.mp4)


**Project alternative proof; prior published answer credited.** Affirmative in ZFC.

Book: Chapter 9, Problem 6.2 (second clause), draft p. 96, marginal 235. [Book page](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=106).

Primary reference: T. Orenshtein and B. Tsaban, Linear σ-additivity and some applications, Trans. Amer. Math. Soc. 363 (2011), 3621–3637, Corollary 2.4. [Article](https://arxiv.org/abs/0906.5136).

## Exact match

Corollary 2.4 also covers S1(Γ,Ω). The book has a separate marginal for the second clause; the same theorem answers both.

Originally recorded as a literature-only answer; reclassified following a distinct project proof, without claiming priority for the result or counting the marginal twice.

## Project alternative proof

The [direct diagonal closed-layer padding proof](../m234/README.md#project-alternative-proof) establishes both clauses, using one selection per row for S1 and finite selections for Sfin. It avoids the general linear σ-additivity theorem used in the published answer. Prior publication credit is retained. [Lean source](../m234/ClosedLayerPadding.lean); [strict audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49197665092) passed for four core lemmas. The complete selection argument is written, not fully formalized.
