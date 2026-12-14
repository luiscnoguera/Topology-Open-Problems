# Proof-reuse screen (secondary research tool)

This optional scanner complements the project's bridge detector. It does not run Lean, change the resolution ledger, or certify a match. A rule maps a small set of independent signals to a proof mechanism, a permitted substitution, and a mathematical obligation. Signals are **not** verified premises: determine their role from the original quantifiers before invoking the detector.

The rules are seeded by the project proofs for [m1061](../../solved/m1061/README.md), [m1567](../../solved/m1567/README.md), [m622](../../solved/m622/README.md), [m1585](../../solved/m1585/README.md) and [m117](../../solved/m117/README.md). Edit the declarative `RECIPES` table in `screen.py` to add new routes. The PDF locator is adapted from the project's rapid screen; no excerpts from the book are exported.

## Run from the repository root

Use the August 2006 760-page draft and an inventory and ledger from the same commit.

~~~sh
python -m pip install -r tools/proof-reuse-screen/requirements.txt
python -m unittest discover -s tools/proof-reuse-screen -v
python tools/proof-reuse-screen/screen.py /path/to/open2.pdf \
  research/pending-inventory/remaining.tsv \
  research/progress-resolutions.tsv /tmp/proof-reuse-output
~~~

- `coverage.tsv`: one row per pending marginal, even when there is no hit. Uses the ledger to exclude resolved entries and rejects a pair of inputs with missing marginal IDs.
- `leads.tsv`: ranked hypothesis checks, mechanism, proposed substitution, and remaining proof obligation. Ties are not mathematical confidence.
- `shared-anchor-leads.tsv`: possible leads for grouped ranges, one per range and recipe. Split such ranges and reread every subquestion; the tool does not assign the lead to every marginal in the group.
- `summary.json`: coverage, counts, and draft SHA-256.

Before feeding a lead to `bridge_discover`, recover the full printed statement, reject false premises imported from nearby exposition, state the one exact new goal, and write the transfer back to the book. A successful Lean sublemma is not publication or a solution.

## Full-inventory run

Input snapshot: main at `6259b644edda4e36c8cb792a1193c37897d26fc1`. Seven routing tests passed. The [run records](run/) contain 1,371 pending marginal rows, with 242 ledger entries excluded. There were 29 individual leads, 1,090 individual no-matches, and 252 pending marginals in 99 shared-anchor groups. Four groups produced five group-level leads. Zero missing pending locators. No new answers are claimed.

Manual spot checks, not a precision estimate:

- **m351**: a direct match for the published Polish-domain converse; not a new theorem or new registered answer.
- **m802**: a genuine fit for the relative deformation template and already a project research lead; the requirement to construct suitable finite trials or a continuous deformation remains.
- **m109 and m110**: the extension template exposes the missing premise. The questions grant bounded extension, but the cited m117 argument needs continuous domination and a suitable finite-coordinate setup. Do not treat either as a transfer without proving that passage.
- **m776 and m1546**: reject for this run. A sphere recognition question is not an orbit-count specification, and completion under the Graev metric is not real-valued function extension. These are limitations of the keyword-based role detection.

This version is a reproducible triage pass. It does not claim to extract all logical roles, and a no-match means only that the current recipes did not match.

## Learn a one-parameter proof family from two solutions

`invariant.py` adds an optional **structural** pass. It does not replace the keyword screen or the Lean bridge detector.

~~~sh
python tools/proof-reuse-screen/invariant.py /path/to/open2.pdf \
  research/pending-inventory/remaining.tsv \
  research/progress-resolutions.tsv /tmp/proof-invariant-output
~~~

1. Encode two recorded proofs as small, typed trees of the steps actually used. The pass keeps equal constructors, abstracts paired disagreements, and shares a variable for repeated identical disagreements. It rejects a root variable and more than one independent variable, and allows only designated slot sorts. Do not put an entire proof or all hypotheses into one opaque slot to force a match.
2. Match new typed cases to the derived template. Keep the book's hypotheses, quantifier order, and answer direction in an explicit wrapper. For each application, write the mathematical obligation not inherited from the seeds. A positive match verifies the shape of the annotated transfer, not the annotations or the obligation itself.
3. Use `invariant-leads.tsv` to choose the shortest unfinished transfers. Keep the book-specific obligations separate unless they too share an established proof. Add new cases in a separate annotation JSON file via `--annotations`. Use `invariant-coverage.tsv` to distinguish an actual typed rejection from a problem that has not been encoded; the keyword output still screens the entire inventory.

### Pilot: finite recovery of identity-starting homotopies

The seeds [m709 and m722](../../research/FiniteTables/Dendroids.md) share compact metric carriers, finite tables, one continuity control for all selected levels, identity at time zero, and recovery by a diagonal limit. Exactly one typed slot varies: **closed conditions on the output rows**. It can require that the last row is constant, that stationary tracks and terminal landing encode a relative retraction, or that final displacement is bounded below by a fixed positive constant. Conditions on several rows, e.g. equality of all terminal values, are allowed if jointly closed. The induced template relies on the existing mathematical recovery proof; the code does not infer it from prose or Lean.

To use a new closed constraint, approximate its input configurations by finite-grid configurations (with the time endpoints included), ensure the constraint residual tends to zero along the same arbitrarily fine levels, and apply closedness to the recovered outputs. In the reverse direction, when needed, approximate a genuine witness by rounding; for a fixed-point-free time-one map use a displacement margin smaller than the minimum over the compact carrier. For hereditary contractibility, choose the control *after* choosing the subcontinuum. Never infer from a valid encoding that feasible tables actually exist.

[Recorded run](invariant-run/) against main at `b399ce003625cedeffaab95f77e941934fd27eae`: 1,371 inventory rows, **six conditional transfers** in the family (m559, m560, m621, m714, m715, m802), three hand-encoded negative controls rejected, and one known control m716 retained but not counted. m621 and m715 were absent from the keyword pass; m621 was already known from manual review. This is a curated pilot, not a blind benchmark, proof, or automatic classification of the remaining inventory.
