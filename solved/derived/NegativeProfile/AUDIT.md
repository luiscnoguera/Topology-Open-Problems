# Audit scope — m826

Successful [run 49418605765](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49418605765), job 152112731802, commit 563f1258a6ea0379e3981cc519019b6c4b9f6cbb. Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Both exact source files compiled with warnings as errors, no sorryAx. Seventeen printed declarations (including the topology definition), all depending only on standard axioms or none.

NegativeProfile: exclusionOpen_open, exclusionOpen_sound, exclusionOpen_maximal, negative_sound, active_singleton_omits, code_basic_open, factor_surjective.

WitnessForest: fan_univ, fan_inter, fan_sUnion, fanTopology, root_converges, image_trace, fan_preimage, fan_image, fan_surjective, evaluate_preimage.

Initial profile-only audit 49417623359 succeeded. Combined attempt 49418270726 failed to discharge membership of the universal set in an ultrafilter; the explicit filter coercion and univ_mem corrected this before the successful combined run.

The actual fan topology, its root convergence, preimage and image laws and surjectivity are formally checked. The recursive Conv witness realization, the global forest comparison, triquotient cancellation, and the deletion criterion are complete written proofs; not formalized end to end. The previous [capture kernel audit 49406149836](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836) is reused. The general result does not depend on the asserted target-cardinal cutoff of the published transfinite tower theorem. The intermediate negative-profile proof is supplementary, not an additional marginal. No historical priority claim or named-class classification.