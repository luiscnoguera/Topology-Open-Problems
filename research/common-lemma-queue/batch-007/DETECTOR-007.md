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
| [49230229029](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49230229029) | corrected ProfileRecovery | in progress at last inspection; no outcome claimed |

The correction (06a2d2b950ff38f0154af32814d72c70842f157d) makes the existential binders explicit and parenthesizes the countable intersections. The corrected source represents the proposed CL-009 global recovery goal; no proof is supplied. Local profile equality follows manually from the two opposite containment hypotheses, but the detector's Profiles abstention is not a certificate. The CL-008 global route is retired for mathematical/literature reasons independently of detector outcomes. No original problem is certified end-to-end by these runs.
