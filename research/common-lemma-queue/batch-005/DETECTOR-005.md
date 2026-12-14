# Detector 005 — exact structural goal and finite-capture residual
Pinned detector 16f177aeb6c95e46960547de080a3ec3c0bcb098; target 16a4fc4c35881a8b68586a6997dedf4cd8b8383b.
Run https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49226416236, job 151439793752, completed success (workflow success does not mean theorem proved). Logs and uploaded frontier/replay artifacts inspected.
| Probe | Result | Evidence |
|---|---|---|
| ProbeBorelCapture.lean | valid abstention, exit 1 | exact quantified CL-007 goal elaborated; budget=false; Set.exists_set_mem_of_union_eq_top failed unification |
| ProbeLateCapture.lean | valid abstention, exit 1 | finite-hit residual; budget=false; Set.PartiallyWellOrderedOn.exists_min_bad_of_exists_bad failed unification |
| ProbePairCapture.lean | term found, exit 0, independent replay passed | Set.mem_of_subset_of_mem and Set.mem_diff_of_mem recover membership from inclusion A\\E ⊆ B, x∈A, x∉E |

The final local term is not a construction of V_n or L_n. No theorem claiming CL-007 or complete book answers was certified. The finite-hit transfer has a written proof in CL-007.md; no formal end-to-end proof claimed.

## Previous outstanding run 004
Run https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49225415982, job 151436529107, completed success. ProbeAdaptiveGamma: detector exit 1, valid abstention, budget=false, zorn_le₀ failed unification, no explicit term available, no independent replay. Its hypothesis/payoff differs from CL-007 and no identification is justified.
