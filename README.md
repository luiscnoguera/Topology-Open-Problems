# Topology Open Problems

A research laboratory for the problems collected in Elliott Pearl (ed.), *Open Problems in Topology II* (Elsevier, 2007, ISBN 9780444522085). We study published solutions, extract reusable mathematical structures, test equivalent reformulations and eventually verify proofs in Lean 4 and mathlib.

## Starting point

- [Problem registry](PROBLEMS.md): a dated, preliminary literature audit with separate statuses for established solutions, independence, conditional results, preliminary claims and unresolved verification.
- [Resolved problems](solved/README.md): bibliographic evidence and the mathematical techniques worth reusing.
- [Literature and audit protocol](literature/REFERENCES.md): sources and coverage limitations.
- [First structural research direction](research/cover-obstruction-trees.md): covering witnesses, obstruction trees and ordinal ranks, with a concrete target in the Lviv chapter.
- [Research methodology](METHODOLOGY.md): criteria for accepting new definitions, counterexamples and proofs.

The [publisher's contents](https://shop.elsevier.com/books/open-problems-in-topology-ii/pearl/978-0-444-52208-5) identify 70 chapters in nine parts. This repository starts with a selected, source-linked audit, not an exhaustive transcription or a complete classification of the book. Unreviewed problems are not automatically open. We preserve the book's numbering where verified and use chapter-qualified names elsewhere.

The initial audit identifies three published ZFC resolutions, one established independence result, one preliminary conditional announcement and two research-status entries. Related literature is kept separately until its exact correspondence to the book is checked. No original solution or Lean-verified result is claimed at this stage.

## First candidate theorem: P1004

A [quantitative product proof](research/p1004-ordinal-product-bound.md) develops the consecutive-block construction of Satkiewicz (2013) into an ordinal descent argument. For countable ranks a and b, the candidate bound is

```math
\mathrm{trasdim}(X\times Y)\le (b+1)\cdot a+b.
```

In particular F(xi)=(xi+1)·xi+xi would answer Question 1004 affirmatively. This is a complete written candidate argument, awaiting independent expert review, prior-art assessment and Lean verification. It is not included in the externally resolved count. The [alternative abstractions](research/alternative-abstractions.md) record a colored-chain reformulation and two counterexamples to naive uniformization. Finite combinatorial regression tests passed on 26 hereditary spreading families (676 ordered pairs, 8,781 strict edge checks), plus 275 length-threshold checks. Run `python -m unittest discover -s tests -v`. Finite tests are not a proof of the ordinal theorem.

## Research principle

Study what made established solutions possible before attempting the remaining conjectures. A new formulation must preserve the original hypotheses and conclusion (or explicitly state the direction of implication); no weakened statement may be reported as a solution of the original problem. Formal verification is a separate milestone from literature classification.

Last audit: 2026-12-09.
