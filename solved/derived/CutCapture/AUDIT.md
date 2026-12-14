# Audit scope

Lean 4.19.0; Mathlib pinned to c44e0c8ee63ca166450922a373c7409c5d26b00b. Successful [first run 49409196225](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409196225), commit 4f509b0f6fa5645ba8fd167fe79c074dfe41d29d; successful [combined run 49409813709](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709), commit 0a4bf0bef58cc3f4966d447d13d8527f4feca587, job 152081708913. Both files compiled with warnings as errors and no sorryAx. Log lists only propext, Classical.choice, Quot.sound for all five declarations:

- CutCapture.collision_ultrafilters
- CutCapture.unique_of_cut_avoidance
- CutCapture.graph_marginal_unique
- MarginalCapture.off_graph_coupling
- MarginalCapture.component_obstruction

The exact audited source files are copied unchanged here. The topological equivalences, ideal construction, poset counterexample, tagging space, and application of published descent results are complete written proofs, not end-to-end Lean theorems. No assertion of historical priority. m826 is partial and not counted.
