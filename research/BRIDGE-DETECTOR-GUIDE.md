# Mathematical Bridge Detector: user guide

The detector helps with three separate jobs: finding a Lean proof for a concrete goal, diagnosing where a candidate route stops, and checking whether a reformulation loses essential information. A search result is not a proof until the extracted term compiles independently. A proof of a subgoal is not a solution of the original problem.

**Reproducible detector revision:** [`16f177ae`](https://github.com/luiscnoguera/Topology-Open-Problems/commit/16f177aeb6c95e46960547de080a3ec3c0bcb098). See the detector branch’s [implementation guide and examples](https://github.com/luiscnoguera/Topology-Open-Problems/blob/16f177aeb6c95e46960547de080a3ec3c0bcb098/research/next/README.md). All commands below refer to this revision.

## 1. Set up a dedicated checkout

The detector lives on `research-astra-bridge-next`, not on `main`. A separate worktree keeps ongoing research and uncommitted changes out of the detector checkout. Run these commands from an existing clone; use an unused worktree directory.

```sh
git fetch origin research-astra-bridge-next
git worktree add --detach ../topology-bridge 16f177aeb6c95e46960547de080a3ec3c0bcb098
cd ../topology-bridge
lake exe cache get
lake env lean --version
```

Use Node.js and the repository’s pinned Lean toolchain (Lean 4.19.0 at this revision) and Mathlib manifest. Use the cache for the pinned dependencies; do not update the manifest just to run the examples. The runners execute Lean source: use only reviewed local files.

## 2. Choose the mode

| What you need | Command or tactic | What it returns |
| --- | --- | --- |
| Find Mathlib rules without supplying their names | `by show_term bridge_discover` in a file passed to the frontier runner | A bounded, automatically selected Mathlib search; an explicit term or a partial route. |
| Try the focused and then the original broad engine | `by show_term bridge_both` in the frontier runner | The focused fixed-pool search, with the original broad search as fallback. It does **not** call `bridge_discover`. |
| Try only the original engine | `by show_term bridge_search` | The original broad search. Useful as a comparison or fallback. |
| Supply a specific replacement rule pool | `by show_term bridge_frontier [IsCompact.isClosed, IsCompact.image]` | Search restricted to that pool. Empty brackets select the built-in pool, not automatic selection. |
| Diagnose a Lean route | `--lean-frontier FILE.lean` or `--frontier-report FILE.lean` | Human-readable output or structured JSON. The JSON wrapper preserves the Lean exit code. |
| Check a typed reformulation | `--explain REQUEST.json` | Candidate symbolic routes, pending premises and potential repairs. This is not Lean verification. |
| Check incidence with a finite model | Pass an incidence packet as the input file | A bounded check of the encoded constraints, not a general mathematical counterexample. |

The legacy CLI, tactic and incidence formats are unchanged. Read the [legacy reference](https://github.com/luiscnoguera/Topology-Open-Problems/blob/16f177aeb6c95e46960547de080a3ec3c0bcb098/research/BridgeProIntake.md) before changing an existing workflow.

## 3. Run a positive goal and a negative control

```sh
node research/BridgeProIntake.mjs --lean-frontier research/next/Discover.lean
node research/BridgeProIntake.mjs --frontier-report research/next/Missing.lean > missing.json
node research/BridgeProIntake.mjs --explain research/next/network.json > explanation.json
node research/BridgeProIntake.mjs research/BridgeIncidenceExamples/P92.json
```

The second command deliberately exits nonzero because its goal is not proved. Run the other commands separately if your shell stops on errors. `Discover.lean` uses `bridge_discover` without a supplied rule list; `Missing.lean` is the focused frontier control, not an automatic-selection benchmark. To reproduce the paired automatic-selection experiment, run `node research/next/discover.mjs`.

In the shared-witness example from m460, the full goal yields `Disjoint.mono hp (closure_minimal ht hD) hd`. The independent replay also verifies that openness of the separating set is unnecessary. Removing the prefix-closure inclusion leaves `closure A ≤ U` as a sufficient missing premise on the reported route. With only pointwise inclusion, the focused control suggests `IsClosed U` as one sufficient repair, not a necessary hypothesis. These results do not construct the separating set and do not solve m460.

## 4. Use it on your own proof

1. Write one Lean theorem per obligation. Include the original assumptions, the precise target and `#print axioms theoremName`. Do not add the desired intermediate conclusion just to close a goal.
2. Run automatic discovery first. Read the reported goal, context, proof steps, remaining obligations and budget flag. A missing premise is specific to the route found; it is not necessarily unavoidable or minimal. A timeout, instance error or empty search is not a refutation.
3. If a search emits a term, put the explicit term in a separate ordinary Lean file with the necessary Mathlib imports and no search tactic. Recompile with `lake env lean -DwarningAsError=true path/to/Replay.lean`. Inspect `#print axioms`; reject `sorryAx` and any extra axioms beyond the project policy (`propext`, `Classical.choice`, `Quot.sound`).
4. For a partial route, test the missing obligation as its own goal, or prove a weaker sufficient repair. Check that the same set, map, point, topology or witness is used across every premise. In particular, pointwise witnesses are not necessarily one shared witness, and membership in a closure is not membership.
5. Keep the input goal, tactic, detector and target Git revisions, trace, and independent replay. Label the outcome: replayed proof, conditional route, finite control, or abstention. Record separately what remains to return to the original theorem.

## 5. Evaluate it without overclaiming

```sh
node research/next/discover.mjs
node research/next/holdout.mjs
```

These scripts write result files in the checkout. Inspect changes before committing. The [frozen holdout inputs](https://github.com/luiscnoguera/Topology-Open-Problems/blob/16f177aeb6c95e46960547de080a3ec3c0bcb098/research/next/Holdout.lean) and [raw results](https://github.com/luiscnoguera/Topology-Open-Problems/blob/16f177aeb6c95e46960547de080a3ec3c0bcb098/research/next/holdout-results.json) show five independently replayed positives for **each** of `bridge_discover` and `bridge_search`. Neither discharged the wrong-map control when continuity of the required map was missing. This is a small transfer check, not evidence of a general speed or proof-count advantage. The holdout runner checks extracted replays, but future CI alone is not a substitute for checking that the expected declarations and the intended negative diagnostic actually appear.

For a new comparison, freeze the inputs before tuning, use the same external resource limits, withhold the answer theorem, and compare expected replay names and the exact missing premise. Measure whether the tool helps recover a decisive bridge, not how many lemma names it lists.
