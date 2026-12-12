# Scoped detector traces — continuation

Frozen engine and library SHA f039e161c5c092927fab9f5154b41ff808fdf55d. [Exact scoped run 48994201611](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48994201611), job 150695441411, completed successfully. Script FiftyScopedContinuation.mjs. The old catalogue queries were NOT intentionally repeated; their workflow ran automatically on the initial repair push and was changed to manual dispatch thereafter.

| ID | Manual translation, exact scope | Automatic trace |
|---|---|---|
| P84 | Closed countable-to-one metric image, no supported typed goal | No query/chain |
| P88 | Sigma locally finite k-network, no rule for layers/k-semi-stratification | No query/chain |
| P89 | Same family: point-countable closed k-network after manually closing sigma-locally countable layers; subgoal point_countable_csstar | recovered: closed_network_tail (source P82/P83, needs knetwork, closed_knetwork, point_countable; gives point_countable_csstar) |
| P69 | Metrizable consonant non-completely-metrizable existence in ZFC, no game/completion rule | No query/chain |
| P70 | Fixed Y and Z=R: direct greatest splitting closure only; query 'Direct closure of the greatest splitting function space; arbitrary domains and targets.' | recovered: rectangular_step (P57 universal_step_eq_D, step_closed_iff; exact_rectangular_step) → closure_saturation (least pre-fixed superset; direct_greatest_splitting_closure) |

These are two actual engine subgoal traces, not two new theorems or full-goal solutions. P89's finite-union and local-incidence recovery and P70's compact-parameter harmonicity bridge are independent mathematical work. Batch02 reuses the latter step for P72/P73/P79 rather than replaying it. P78 uses repaired TargetRecovery and P81 uses direct Scott-family arguments; the frozen engine does not type them. All remaining batch03/04 full goals are outside the seven-rule vocabulary (consistency, elementary-model, ordered compacta, divisibility/cleavage, BCO and Q17 map conditions); see their proof files for manual routes and exact missing hypotheses. No fake automatic trace was manufactured.
