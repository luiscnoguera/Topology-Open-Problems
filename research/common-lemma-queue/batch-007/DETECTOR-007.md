# Batch 007 detector audit

Pinned detector: 16f177aeb6c95e46960547de080a3ec3c0bcb098 (workflow checkout).
The detector explores local mathematical goals, not the truth of the whole proposed lemma.

| Run | Probe | Observed outcome |
|---|---|---|
| [49228278406](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49228278406) | ClosedLayer | exit 0; IsOpen.sdiff term independently recompiled |
| same | LaterBlock | exit 1; abstention, budget=true |
| same | ResidualBlocks | exit 1; abstention, budget=false |
| [49229750580](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49229750580) | ClosedLayer | exit 0; independent replay passed: closedLayerOpen |
| same | LaterBlock | exit 1; budget=true; ZFSet.not_mem_sInter_of_not_mem did not unify |
| same | ResidualBlocks | exit 1; budget=false; exists_seq_separating did not unify |
| same | Profiles | exit 1; budget=false; Filter.mem_ofCountableInter did not unify |
| same | ProfileRecovery | parser error in existential binder; not an abstention and not mathematical evidence |
| [49230229029](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49230229029) | corrected ProfileRecovery | completed; exit 1, valid abstention, budget=false; precise_refinement_set did not unify |

The correction (06a2d2b950ff38f0154af32814d72c70842f157d) makes the existential binders explicit and parenthesizes the countable intersections. The corrected source represents the proposed CL-009 global recovery goal; no proof is supplied. Local profile equality follows manually from the two opposite containment hypotheses, but the detector's Profiles abstention is not a certificate. The CL-008 global route is retired for mathematical/literature reasons independently of detector outcomes. No original problem is certified end-to-end by these runs.

## Narrowed CL-009: M1 and one chosen base
- [Run 49231806400](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49231806400), job 151457228824: ClosedTrace detector exit 0; strict independent replay rejected deprecated spelling inducing_subtype_val, so workflow stopped before M1Profile. No certified replay in this run.
- [Corrected run 49232206304](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49232206304), job 151458520940, completed success. ProbeClosedTrace exit 0; explicitly migrated inducing_subtype_val to Topology.IsInducing.subtypeVal as suggested by compiler; independent replay passed under warningAsError. ProbeM1Profile exit 1, valid frontier abstention with budget=true; Exists₃.imp failed to unify. No explicit global proof term, no theorem closure.
The new exact probe is in batch-007-minimal. This is not a proof of CL-009 or any original question; the local closed trace is reusable. Keep the revised scope, not both global tasks.
