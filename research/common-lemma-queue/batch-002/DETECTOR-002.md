# Detector journal — batch 002

Pinned detector as in workflow. The mathematical reductions are written, not certified proofs of the pending lemmas.

- First run [49222428115](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49222428115), job 151426902389, [raw artifact 16721377851](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49222428115/artifacts/16721377851).
- CL-002: elaborated goal, genuine frontier abstention; exit 1, no term, budget=false. Failed unification with Set.Finite.exists_maximal_wrt and exists_minimal_wrt among other suggestions. No independent replay possible.
- CL-003: first probe failed elaboration (unqualified MetrizableSpace); the resulting abstention is not valid evidence on the intended goal.
- CL-004: first probe failed elaboration (TychonoffSpace binder unavailable); no valid frontier.
- Corrected CL-003 using TopologicalSpace.MetrizableSpace and CL-004 using explicit complete regularity with T1. Corrected push 92d6b70c509235e5c22b4939fe084133c6bed68b, [run 49222896026](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49222896026), in progress at inspection. Inspect outputs before claiming any additional valid abstention or replay. Do not use successful CI status alone as evidence of a proof.

## Corrected run completed
Run 49222896026, job 151428398964: all three corrected goals elaborated and genuinely abstained. CPEnvelope: failed unification Set.Finite.exists_maximal_wrt; DiscreteCarriers: IsCompact.elim_directed_family_closed; SupportExpansion: zorn_le₀. Exit 1 for each; no explicit term to replay. No closure claimed.
