# Audit scope

[Combined run 49428731085](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49428731085), job 152147942548, commit fb90d106d25b962b9c5e34c26560b9d870890344. Lean 4.19.0; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Eleven printed declarations, warnings as errors, standard axioms or none, no sorryAx.

SelectionCore: recover_strict_increase, preserve_violation, matching_transitive, reserve_decode, opposite_runs, minimal_disjoint.

HubCore: hub_square, hub_contains, contact_from_hub, unique_contact, same_anchor_of_edge (all five axiom-free).

The Python exhaustive pair/triple type table ran successfully with assertions at n=1,2,3,4. Increasing pair-type counts: 1,6,31,160; increasing minimal families: 1,4,13,40; total anti-atoms: 2,8,26,80. This verifies those finite tables, not the general formula on its own. The general proof uses Fubini prefix realizability, Ramsey homogeneity and an increasing piecewise-linear homeomorphism argument. The full complement theorems use the written filter, order-extension and cardinal arguments. None is claimed formalized end to end. First run 49428245302 failed on a missing explicit nonnegativity fact in linarith; corrected run 49428610570 and the combined run succeeded. Exact audited source is retained. The later principal-preorder manuscript is written, not a separate Lean theorem. No historical priority claim or increment to the resolution ledger.
