# Topology Open Problems

A research laboratory for the problems collected in Elliott Pearl (ed.), *Open Problems in Topology II* (Elsevier, 2007, ISBN 9780444522085). We study published solutions, extract reusable mathematical structures, test equivalent reformulations and eventually verify proofs in Lean 4 and mathlib.

**Volume II progress · 1,613 numbered items in the complete prepublication**

**25 project resolutions · 23 external decisions · 1,565 with no closure recorded here.**

![Progress: 25 project resolutions, 23 external decisions, and 1,565 with no closure recorded here, out of 1,613 numbered items](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/main/assets/progress.svg)

<sub>Project transfers count here once, with their sources credited. The blue segment includes questions not yet checked in the literature. [Counting method, edition limits, and statement crosswalk](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/research/PROGRESS-DENOMINATOR.md).</sub>

Results below follow [the main branch](https://github.com/luiscnoguera/Topology-Open-Problems/tree/main). Proof links open there, even when this research branch does not contain those files.

## Our solutions

| Problem | Result |
|---|---|
| [P1004](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1004/README.md) — products and transfinite dimension | An explicit uniform ordinal bound |
| [P1012](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1012/README.md) — WAC does not imply AC | A countably compact ordinal counterexample |
| [P19](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P19/README.md) — Souslin spaces | Negative, using countable cuts off the diagonal |
| [P18](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P18/README.md) — off-diagonal separability | A compact lexicographic counterexample |
| [P20](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P20/README.md) — off-diagonal rectangular cover | Affirmative in ZFC, combining published results |
| [P26](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P26/README.md) — heredity of weak perfection in GO-spaces | Affirmative in ZFC, even for GO-subspaces of weakly perfect T₁ spaces |
| [P29](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P29/README.md) — representation by countable trees | ZFC characterization: removing a countable subset leaves a Gδ subset of ℝ |
| [P1011](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/README.md) — compact inverse semigroups | (a) no; [(b)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011b.md) yes, without assuming Lawson or metrizability of the maximal groups; [(c)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011c-hereditary.md) no, even in the hereditary variant; [(d)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011d.md) no for all six classes |
| [P31 — Aronszajn trees](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P31/README.md) | A Souslin subtree obtained by pruning to cones with interior |
| [P62–P63 — consonance detectors](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P62-P63/README.md) | A characterization for domains with no separation assumptions |
| [P27 — small diagonal](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P27/README.md) | Affirmative by transfer to the order topology |
| [P35 — pseudocompact groups](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P35/README.md) | Every Hausdorff pseudocompact group is 2-starcompact |
| [Ch. 49, Q5.3 — incomplete prototype information](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/Ch49-Q5.3/README.md) | Complete reformulation of (iii): exact observable fidelity, persistence of possible types and of one reconstruction rule; sharp fixed-data characterization for compact prototypes, constructive regimes and impossibility results. Not universal reconstruction. |
| [Ch. 49, Q5.5 — algorithm stability](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/Ch49-Q5.5/README.md) | Joint data/tolerance stability, exact failure radius, branch-complete margin certificates and effective tests for finite semialgebraic traces; adaptive interval-mesh reconstruction with sharp radius 1/40 and persistent stability. |
| [P56](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P56/README.md) — given-class test spaces | Exact characterization by mutual saturation and cofinal bad profiles, for both splitting and admissibility. Arbitrary fixed Y,Z; Lean book-level equivalence. |
| [P57](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P57/README.md) — universal test spaces | Exact characterization by rectangular FIP saturation and centered-filter witnesses. Both predicates, arbitrary fixed Y,Z; Lean book-level equivalence. |
| [P23](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P23/README.md) — irrational Sorgenfrey line | Affirmative in ZFC; ranked split-interval Scott domain. Endpoint-retention core verified in Lean; complete topological construction written. |
| [P53](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P53/README.md) — greatest splitting topology | Direct finite-rectangle open-set criterion and exact saturation closure; certified derived characterization, based on P57 and classical continuous convergence. |
| [P54](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P54-P55/README.md) — regularity of the greatest splitting topology | Negative in ZFC. The project's Lean-certified sequentialization bridge applies Schröder's 2009 counterexample to the book question. |
| [P55](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P54-P55/README.md) — Tychonoffness of the greatest splitting topology | Negative in ZFC by the same transfer: the target is discrete and Tychonoff, but Schröder's function space is not regular. |
| [P49 — restricted Niemytzki planes](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P49/README.md) | ZFC characterization: property (a) iff the boundary subset of the real line is a Δ-set. Both directions proved; tangent-score bridge verified in Lean. |
| [P72](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P72-P73/README.md#failure-of-the-two-requested-properties) — point-countable type | Affirmative in ZFC: the sequential fan is real-harmonic but not of point-countable type. |
| [P73](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P72-P73/README.md#failure-of-the-two-requested-properties) — q-spaces | Affirmative in ZFC: the same real-harmonic fan is not a q-space. |

## Solutions from the literature


| Problem | Result |
|---|---|
| [P1003](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1003/README.md) — asymptotic property C | Affirmative, Bell–Nagórko (2018) |
| [P1006](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1006/README.md) — proper Nagata metric | Affirmative, Higes–Mitra (2008); Lviv problem numbering |
| [P1007](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1007/README.md) — metric characterization of asdim | Earlier result by Sawicki (2013); alternative integer-valued characterization |
| [P1002](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1002/README.md) — realization of ordinals | Affirmative, Wu–Zhu–Radul (2022) |
| [P995](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P995/README.md) — equivariant compactifications | Negative, van Mill (2009) |
| [C23-MALYKHIN](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/C23-MALYKHIN/README.md) — Fréchet groups | Independent of ZFC; not an affirmative result in ZFC |
| [P1009](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1009/README.md) — pseudometric extension | Negative, Repovš–Zarichnyi (2012) |
| [P15](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P15/README.md) — monotone covering properties | Negative, Gruenhage (2008) |
| [P16](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P16/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) |
| [P17](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P17/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) |
| [P22](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P22/README.md) — Souslin spaces off the diagonal | Equivalent to the existence of a Souslin tree (published Proposition 4.3) |
| [P30](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P30/README.md) — Lindelöf Aronszajn lines | Affirmative in ZFC, using Todorčević (1995) |
| [P32](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P32/README.md) — wcU metrizability | Affirmative, van Wouwe (1979) and Gruenhage–Zenor (2009) |
| [P10](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P10/README.md) — separability of monotonically Lindelöf perfect GO-spaces | Equivalent to the Souslin hypothesis |
| [P11](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P11/README.md) — separability of hereditarily monotonically Lindelöf GO-spaces | Equivalent to the Souslin hypothesis |
| [P12](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P12/README.md) — compact Souslin line | Affirmative if a Souslin line exists |
| [P13](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P13/README.md) — Souslin line that is not monotonically Lindelöf | Negative, Gruenhage (2008) |
| [P14](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P14/README.md) — heredity of monotone Lindelöfness | Affirmative in ZFC |
| [P52](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P52/README.md) — universal bound on extent | Negative, Song (2003) |
| [P64 — trivial concordance for finite targets](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P64/README.md) | Negative, Jordan (2012): the discrete two-point space is not a universal target |
| [P65–P67 — trivial concordance](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P65-P67/README.md) | Negative: the target ℕ ⊔ S refutes all three variants; reconstruction of known results |

[Index of our solutions](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/ours/README.md) · [Index of solutions from the literature](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/previous/README.md).

The remaining questions are not necessarily open: their status still needs review. Malykhin's independence result is listed separately from affirmative or negative answers in ZFC.

> The sections below are an earlier research snapshot; the solution tables above reflect the current project record.

## Starting point

- [Problem registry](PROBLEMS.md): a dated, preliminary literature audit with separate statuses for established solutions, independence, conditional results, preliminary claims and unresolved verification.
- [Resolved problems](solved/README.md): bibliographic evidence and the mathematical techniques worth reusing.
- [Literature and audit protocol](literature/REFERENCES.md): sources and coverage limitations.
- [First structural research direction](research/cover-obstruction-trees.md): covering witnesses, obstruction trees and ordinal ranks, with a concrete target in the Lviv chapter.
- [P1004 formal resolution](solved/P1004/README.md): an explicit uniform ordinal product bound, with exact rank comparison and finite abstraction tests; awaiting independent review.
- [Research methodology](METHODOLOGY.md): criteria for accepting new definitions, counterexamples and proofs.

The [publisher's contents](https://shop.elsevier.com/books/open-problems-in-topology-ii/pearl/978-0-444-52208-5) identify 70 chapters in nine parts. This repository starts with a selected, source-linked audit, not an exhaustive transcription or a complete classification of the book. Unreviewed problems are not automatically open. We preserve the book's numbering where verified and use chapter-qualified names elsewhere.

The initial audit identifies three published ZFC resolutions, one established independence result, one preliminary conditional announcement and two research-status entries. Related literature is kept separately until its exact correspondence to the book is checked. No externally validated original solution is claimed. P1004 now has a Lean-verified integrated theorem in the finite-scale derivative convention; see the formal verification report below. Scientific priority and independent review remain open.

## Internally verified resolution: P1004

A [quantitative product proof](research/p1004-ordinal-product-bound.md) develops the consecutive-block construction of Satkiewicz (2013) into an ordinal descent argument. For countable ranks a and b, the candidate bound is

```math
\mathrm{trasdim}(X\times Y)\le (b+1)\cdot a+b.
```

In particular F(xi)=(xi+1)·xi+xi answers Question 1004 affirmatively in the formalized convention. This is a complete written argument with its integrated theorem checked in Lean 4; independent expert review and prior-art assessment remain pending. It is not included in the externally resolved count. The [alternative abstractions](research/alternative-abstractions.md) record a colored-chain reformulation and two counterexamples to naive uniformization. Finite combinatorial regression tests passed on 26 hereditary spreading families (676 ordered pairs, 8,781 strict edge checks), plus 275 length-threshold checks. Run `python -m unittest discover -s tests -v`. Finite tests are not a proof of the ordinal theorem.

## Historical candidate proof notes

[Problem 1004: quantitative block-rank bound](research/P1004-block-rank.md) proposes a uniform countable ordinal bound for the transfinite asymptotic dimension of products. It combines the known covering-block construction with an ordinal decreasing potential. The [finite scheduler test](experiments/test_block_rank.py) passed 625 tree-pair cases and 13,600 transition checks; it is not a proof of the transfinite theorem. Independent review and priority research are pending. The integrated theorem has been checked in Lean 4.

## Formal verification of P1004

[Archive of the mathematical proof and exact Lean source](solved/P1004/README.md). [Main CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183) passed all 21 theorem audits and all finite regression suites.

[Lean source](P1004.lean) · [Verification report and definition crosswalk](research/P1004-formal-verification.md) · [Successful integrated Lean run](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48365598813).

The verified theorem `P1004.P1004_uniform` establishes the uniform ordinal bound for the explicit finite-set obstruction recursion. Its proof uses no `sorryAx`; the reported foundational dependencies are `propext`, `Classical.choice` and `Quot.sound`. This is a formal mathematical result, not a claim of previously unknown scientific priority. CI also checks the positive-scale convention and common diameter bounds.

## Common certificate framework

[Verified derived results](solved/derived/README.md) and [common abstraction framework](research/common-certificate-framework.md) connect rank simulations, block composition, sequential composition and saturation. The framework records scope limits and next proof obligations.

## Research principle

Study what made established solutions possible before attempting the remaining conjectures. A new formulation must preserve the original hypotheses and conclusion (or explicitly state the direction of implication); no weakened statement may be reported as a solution of the original problem. Formal verification is a separate milestone from literature classification.

Last audit: 2026-12-09.
