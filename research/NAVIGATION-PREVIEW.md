# Navigation preview

The front page gives a short introduction and five examples. The detailed solution index still carries curated write-ups and verification links. The numerical and proof-tool views below use the same resolution ledger so one numbered question is counted once.

| Input | Used for |
|---|---|
| [Resolution ledger](progress-resolutions.tsv) | Resolved status, attribution, answer source, scope, and progress totals |
| [Pending inventory](pending-inventory/remaining.tsv) | Book locations for marginals without a recorded closure |
| [Proof-method assignments](proof-methods.tsv) | Optional links from a marginal to a documented proof step |

A missing method assignment never removes a solution or changes the counter. The assignment table seeds the demo from the existing README, not from guesses based on titles. Unnumbered questions and partial results stay in the curated indexes and do not enter the generated count.

Run `python3 research/build_navigation.py` to refresh the progress block, SVG, and two generated indexes. Run it with `--check` to check that they match the inputs. The script rejects duplicate, missing, or conflicting marginal records. When registering an answer, update the ledger and pending inventory, then optionally assign the proved method and rebuild. This preview does not change the publication workflow or add a required CI job.
