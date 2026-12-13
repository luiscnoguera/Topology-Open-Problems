# Volume II: solved-to-open bridge batches

This branch is a transfer search, not a change to the solution count. It builds on the
[volume-wide locator pass](../fast-scan/README.md) and the same pinned detector
(16f177aeb6c95e46960547de080a3ec3c0bcb098). Main and its solved counter are untouched.

## Reproduce the batch pass

Use the locally available complete August 2006 draft; the PDF and extracted
question prose are not republished here. The old input preparation verifies
the PDF hash and applies the statement-level draft m81/m82 correction for
P82/P83. This experiment retains those 1,563 distinct unresolved-in-the-index
locator rows. A locator can share context with a distinct lettered subquestion.
Entries in review.tsv are separately annotated where needed.

```sh
git fetch origin main:refs/remotes/origin/main research-fifty-recovery-triangles:refs/remotes/origin/research-fifty-recovery-triangles
python3 research/fast-scan/prepare.py /path/to/open2.pdf /tmp/reuse-private.json
python3 research/bridge-reuse/run.py /tmp/reuse-private.json research/bridge-reuse/results --size 64
```

* The [contracts](contracts.json) separate each solved anchor's input, output,
  and prohibition. The script loads the actual BookTheoremLibrary records and
  ranks only evidence linked to those solved anchors (audited project modules,
  selected exact written archive statements, and archived examples). It omits
  generic Mathlib-only matches, manuscript headings, and project open goals.
* All 1,563 targets were processed sequentially in 25 batches of at most 64.
  Chapter 3 is prioritized, then other early chapters, then draft order.
  Only retrieval results are automated. Each batch has a traceable locator,
  gated contract candidates and at most three exact project declarations.
  [Counts](results/summary.json) and [source addresses](results/source-index.json).
* `contract-lead` is a topical lead with a reviewed transfer contract; it
  does not say the problem meets the contract. `retrieval-lead` is weaker.
  No match is not a negative mathematical result. `thin-context` needs
  separate statement intake. The paused targets are indexed, not reopened.
* In [review.tsv](review.tsv) a written hypothesis and conclusion audit
  overrides any retrieval suggestion. For cross-edition use local problem
  numbers and exact statements rather than assuming that repository P numbers
  equal draft marginal numbers.

## First audited result: P74 from P62–P63

For unrestricted domains, Z-harmonicity implies consonance universally iff Z
contains a Sierpinski subspace. Sufficiency is P62/P63, since harmonicity
implies Z-consonance. For necessity reuse the open generic extension of a
dissonant space from P62/P63 (the rationals are the published input). In the
absence of a strict specialization pair all values of a continuous function
on the extended domain belong to exactly the same open sets as its value at
the generic point b. Consequently the inverse image of W under evaluation
on C(X,Z)×X is exactly the rectangle [ {b},W ]×X. This is open for the
compact-open topology on the first factor, so this topology is conjoining.
The standard inequalities between compact-open, Isbell and greatest
splitting, and the greatest-splitting universal property, give equality of
all three. The extension is not consonant, since its open subspace is the
original dissonant witness. This does not classify implications restricted
to T1 domains.

[Printed Q14](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33).
The integrated [P74 theorem](P74HarmonicTransfer.lean) was recompiled
with warnings as errors and only standard axioms. The Lean theorem takes
a dissonant-space witness as an explicit hypothesis: the dissonance of
the rationals is the external input (Costantini–Watson,
[On the dissonance of some metrizable spaces](https://www.sciencedirect.com/science/article/pii/S0166864197000965)).
No priority claim.

## P79: the common certificate presentation

[P79CommonPresentation.lean](P79CommonPresentation.lean) verifies the
actual book-scope biconditional **under the certificate interpretation**.
The equality between compact-open and the greatest splitting topology
forces equality with the intermediate Isbell topology. From those two
equalities use exactly the same discrete labeling source for both
P80's return condition and P81's rectangle condition. Conversely both
conditions on one map give the two equalities on its destination.
The source in the theorem is regular locally compact, without adding
a separation requirement to the destination. This composes existing
results, not a characterization by an independent classical map class.
No solved-counter promotion is made.

## Detector trace and replay

The executable [frontier inputs](goals/) were run in a detached detector
checkout. [Reduced trace](frontier-results.json): P74 found the product
rule but did not discharge openness of the entire second factor; P79
abstained on the order sandwich; P83 recovered the compact/closed
intersection term and it replayed independently. The first two were
proved manually. These are subgoals, not solver claims. See
[ReplayGoals.lean](ReplayGoals.lean) and [axiom audit](axioms.txt).

For a Lean replay, compile `RelationalCertificates.lean`,
`P56P57Certificates.lean`, and `P53RectangularClosure.lean` from main's
pinned input `5a28f7efb4ee4b116b958fdea6b3fe48d3a414fc`, using the published
files under `solved/`. Compile `P80ReturnPatches.lean` and
`P81RectangleTransfers.lean` from `b3d100041aaa4d353b7755f62960898fe20ca5e0`,
in that order. Put the generated oleans on LEAN_PATH, then compile the two
transfer files here with Lean 4.19.0 and `-DwarningAsError=true`. The Mathlib
pin is `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

Run `python3 research/bridge-reuse/verify.py` to check unique coverage,
evidence references, and rebuild [the remaining candidate queue](queue.tsv).
The next pass should prefer its unreviewed contract leads and record
concrete matches or mismatches in review.tsv, rather than repeating this
automated scan.

## Reviewed follow-up batches

- [Batch 01](batch-01/README.md): ordered-space questions, exact known consistency transfer, formal clopen coding, and compact real-target cleavage.
- [Batch 02](batch-02/README.md): compact traces and both published answers to Chapter 4 Q15.
- [Batch 03](batch-03/README.md): weak separation, ordered basis types and countable networks.
- [Batch 04](batch-04/README.md): exact published consistency answer for Chapter 23 Q4 and a Dowker rank certificate.
- [Batch 05](batch-05/README.md): group topologies, function-space obstruction, and compact lifts versus metric presentations.
- [Batch 06](batch-06/README.md): two published answers on sequence-covering maps, plus network and star-covering subcases.

The six follow-up batches reviewed 48 distinct pending IDs in parallel. Their [assignment](batch-plan.tsv) is disjoint. Reference results, restricted deductions, and detector replays are separated in the ledger; no automatic closure, main-branch edit, or solved-count increment was made.
