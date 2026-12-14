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
