# Scoped intake for the fifty-question detector replay

The original English reader covers a small set of surface forms. Its abstention is not a finding about whether a missing theorem exists. This patch adds a separate entry point for a human-reviewed query: grounded predicates, explicit branches and cases, the status and provenance of each premise, and a declared goal scope. It runs the existing search planner over executable bridge contracts drawn from the project’s written and audited sources. The broad lexical catalogue remains a discovery tool; its search hits are not admitted as theorems.

An unchanged statement from the frozen register can use a reviewed translation, locked by SHA-256. Unknown or edited statements abstain at intake. A well-formed typed goal with no bridge reports a different state from an open-premise trace. The latter records the exact missing atom, source, proof tree and the scope of the conclusion. Neither a partial route nor the replay of a previously written route is a new proof.

## Exact comparison (initial scoped-intake revision)

Replay the frozen register at `cb55356d29f14ac4530c8860436e05f0ff72899f` against the original detector and catalogue at `f039e161c5c092927fab9f5154b41ff808fdf55d`.

- Original free-text reader: 47 abstentions, 3 blocked matches, 0 proposed routes. The original runner also manually scoped 3 rows; these are not an additional 3 successes.
- Scoped replay: 18/50 rows with open-premise routes, 32 still unsupported. The 18 rows contain 20 scoped cases: 6 original-direction routes (five IDs), 7 components, 6 special cases and 1 reduced obligation. Each case still has open inputs; some inputs are bibliographic evidence, not mathematical gaps.
- The replay uses manual semantic translations and known bridge cards. This is a coverage and regression exercise, not a blind benchmark of new discoveries or automatic text parsing. It did not launch Lean, close a numbered question or modify the fifty-problem register. The frozen register includes P1001 and does not include P49; do not conflate it with a revised cohort.

For the current combined workflow and updated counts, see [Pro intake](BridgeProIntake.md).

For example, P83's closure route demands point-countability of the **closure family**, while P92 requires a condition on the **same map** (a finite-boundary condition or a uniform lift). P48 has separate normal and countably paracompact branches. P87's two-rule trace produces only one closure-preserving layer, not the required sigma-network.

## Reproduce

From the repository root (Node and Python 3), with both pinned revisions available locally:

```sh
BASE=f039e161c5c092927fab9f5154b41ff808fdf55d
REGISTER=cb55356d29f14ac4530c8860436e05f0ff72899f
TMP=$(mktemp -d)
mkdir "$TMP/detector"
git archive "$BASE" research | tar -xf - -C "$TMP/detector"
git show "$REGISTER:research/FiftyDetectorRun.mjs" > "$TMP/FiftyDetectorRun.mjs"
git show "$REGISTER:research/FiftyRecoveryRegister.json" > "$TMP/FiftyRecoveryRegister.json"
(cd "$TMP" && node FiftyDetectorRun.mjs detector > legacy.log)
node --test research/BridgeScopedIntake.test.mjs
node research/BridgePlanner.mjs
node research/BridgeFiftyReplay.mjs "$TMP/FiftyRecoveryRegister.json" "$TMP/research-traces.json"
```
