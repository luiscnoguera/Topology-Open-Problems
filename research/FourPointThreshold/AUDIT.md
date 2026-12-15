# Audit scope

The five-declaration kernel passed run [49439527582](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49439527582), commit 55388c876bff35a87edc509a2f4677103f300d11, job 152185068324. The initial run 49438808204 failed on implicit order types; explicit quotient-type binders corrected it. Three additional selector lemmas are on the research branch at 60b908c720cdc9034bd3d82946fb1bbd707d3ce8, with [run 49439801467](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49439801467) not yet confirmed successful at integration time. Main retains the exact already-audited five-declaration source.

Lean 4.19.0, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The confirmed five declarations are min_not_max, max_not_min, four_extrema, at_most_one_near, two_choices. Four are axiom-free and two_choices uses only standard axioms. The workflow uses warnings-as-errors and checks for sorryAx. 

The classification theorems, uniformity/filter reductions, and cardinal reserve arguments are full written proofs, not end-to-end Lean formalizations. No original marginal is added to the resolution ledger. Independent review remains appropriate.
