# Audit scope

[Successful run 49441357121](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49441357121), job 152191320372, commit a861419c471ff44e3dd5875e310cce90f04ff496, exact ProximityCore.lean blob f71f577d609df84d07c536d55e25454c2f2318da. Lean 4.19.0; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

Five checked declarations: distinct_contact_impossible, shared_contact, extend_transitive, strict_interval_disjoint, row_decision. The last is axiom-free; the others depend only on propext, Classical.choice and Quot.sound. Warnings as errors; no sorryAx.

The audit verifies elementary relation and filter steps. The Stone proximity, contact existence, finite binary selection, cardinal normalization, Fubini count, and transfinite nested-chain arguments are written proofs, not end-to-end Lean formalizations. The finite-binary manuscript was added after this audited commit without modifying the audited Lean source. No original marginal counted; independent mathematical review remains appropriate.
