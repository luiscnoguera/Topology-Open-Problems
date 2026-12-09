# Topology Open Problems

A research laboratory for the problems collected in Elliott Pearl (ed.), *Open Problems in Topology II* (Elsevier, 2007, ISBN 9780444522085). We study published solutions, extract reusable mathematical structures, test equivalent reformulations and eventually verify proofs in Lean 4 and mathlib.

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
