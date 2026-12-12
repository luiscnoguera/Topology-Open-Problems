# Finding a missing bridge

Run from the repository root. The old intake, goal tactic and incidence format are unchanged. [The old commands and scope](../BridgeProIntake.md) still apply. All new commands are opt-in.

## A missing premise in a real Lean goal

Use the pinned Lake project with the cached Mathlib release. Only run locally reviewed Lean files. These commands execute code. Never feed a manuscript or a search hit to Lean. The report accepts the same trusted source format as the original runner.

```sh
lake update
lake exe cache get
node research/BridgeProIntake.mjs --lean-goal research/BridgeGoalChainReplay.lean
node research/BridgeProIntake.mjs --lean-frontier research/next/Combined.lean
node research/BridgeProIntake.mjs --lean-frontier research/next/Probe.lean
node research/BridgeProIntake.mjs --frontier-report research/next/Negative.lean
```

The last command exits 1 **by design**. Read `routes[0].first` in its stdout. Let S = f '' A. We have compact K, S ⊆ K, continuity of g on K and a Hausdorff target. The baseline requests compactness of g '' S. The new trace proposes **IsClosed S**. It also shows failed instance synthesis on other branches separately. There is no topology on X in this example.

1. Closedness of S in the ambient space and S ⊆ K give compact S by `IsCompact.of_isClosed_subset`.
2. Restrict continuity to S via `ContinuousOn.mono`.
3. Apply `IsCompact.image_of_continuousOn` and then `IsCompact.isClosed`.

This is one sufficient repair. The negative run used its 512 units, so there is no claim of minimality. The missing hypothesis matters. For instance take the identity maps on the reals, K = [0,1] and A = (0,1). The conclusion fails. [Probe](Probe.lean) adds the premise explicitly. [Replay](Replay.lean) contains the recovered proof and a harder composition through a union and a further continuous image. The latter required six rule applications. Neither result settles a book question.

For proof completion, use `by show_term bridge_both` with the new runner. It tries the focused pool first and then the broad original tactic. In a cross-check on the six original chain targets, the narrow pool alone missed the locally finite union and the conjunction. The combined tactic closed all six. A failed first branch rolls back its trace. For diagnosis run the frontier directly.

Use `by show_term bridge_frontier []` in a reviewed file. Empty brackets select a fixed pool of 15 general Mathlib rules for compactness, closedness, continuity, products, images and connectedness. Supply an explicit replacement pool such as `[IsCompact.isClosed, IsCompact.image]` for a targeted search. There is no automatic promotion of project or catalogue hits. For wider Mathlib retrieval try the original `bridge_search` as well.

The Lean search tries local hypotheses and actual Lean applications with reversible metavariable assignments across siblings. It first avoids expanding unresolved object metavariables for up to 180 units, then releases this restriction with the remaining budget up to 512, depth six. A unit is a visited task or attempted application. It keeps the first full proof or favors fewer pending propositions and more uses of local facts. It skips cycles. The default pool filters by syntactic head. For explicit pools, siblings matching local heads go first and ground goals can try rules with different heads using Lean unification. This is incomplete, including for definitionally equal heads. Partial routes throw an error rather than adding a premise. Only the complete term goes through the existing axiom filter. Check the independent replay before claiming verification.

`--frontier-report` wraps stdout and stderr in `bridge-lean-run.v1` and preserves the Lean exit code. Each `lean-frontier.v1` record contains the local context, original goal, rule signatures, modules, positional arguments including implicit arguments, pending types, first obligation, remaining obligations and budget flag. The first six rejected applications are sampled. Error categories use Lean message text and can be incomplete. Timeouts, instance synthesis errors and failure to elaborate are not mathematical refutations. A printed term alone is never a replay certificate.

## A shared-parameter regression from a research branch

Run `node research/next/shared.mjs` to reproduce [the traces](shared-results.json). [Source by Luis Noguera's project](https://github.com/luiscnoguera/Topology-Open-Problems/blob/b5bcdd0fa6738e263c9dc0688f20b4df52f5a761/research/M460ExternalBridgeGoals.lean), declaration m460_prefix_tail. This is an existing auxiliary goal, not a new solution. The benchmark hides the original declaration and explicitly supplies only Disjoint.mono and closure_minimal.

The old automatic search asked for disjointness of A and closure B. With the explicit pool, strict head filtering stopped at closure B ≤ D because closure_minimal concludes a subset relation. Matching the shared witness hd first binds both sets. Lean can then check the inclusion despite the difference in notation. [The independent replay](SharedReplay.lean) eliminates the unused openness assumption and keeps the essential prefix inclusion. The term is `Disjoint.mono hp (closure_minimal ht hD) hd`.

| Input | First obligation on the selected route |
| --- | --- |
| [Full prefix inclusion](Shared.lean) | None, proof replayed without openness |
| [No prefix information](Missing.lean) | closure A ≤ U |
| [Only pointwise avoidance via A ⊆ U](Weak.lean) | IsClosed U, sufficient and stronger than needed |

For the weak input take A = U = (0,1), B = D = {0} in the real line. The two closures intersect. A repair could preserve the original inclusion of the closure or establish closedness of U. Nothing in the run constructs such a separator for a general space.

## Typed requests and finite controls

```sh
node research/BridgeProIntake.mjs --summary
node research/BridgeProIntake.mjs --explain research/next/network.json
node research/BridgeProIntake.mjs --explain research/next/label.json
node research/BridgeProIntake.mjs research/BridgeIncidenceExamples/P92.json
```

Use `schema: bridge-request.v1` and either `text` in the [existing grammar](../BridgeCompositional.md) or a positive `goal` atom and `premises` array. Optional `knowledge` replaces the default vocabulary and templates with the compositional format. `translatedPremises` lists additional positive atoms to compare against the original facts. They are never assumed. The comparison is syntactic. `budget` bounds route expansions (1–10000, default 512). `universe` bounds positive model sizes (1–3, default 2). Shape errors fail explicitly. The original grounding and anchor constraints still apply.

The reader indexes rule heads, grounds backward from the target, propagates known facts forward on the resulting graph and orders pending states by cost. State keys retain grounded edges and sibling bindings. Deduplication keeps one trace per sorted missing set, up to three outputs. Results prefer fewer gaps, then reward use of supplied evidence. Heuristic cost does not measure intrinsic mathematical difficulty. In `bridge-explanation.v1`, read each case independently, including the reverse direction. Check `first`, `afterFirst`, `remaining`, `steps`, `repairs`, `observations` and `extra`. A null first gap may still use written statements. All symbolic routes remain research hypotheses. A null revision means no pinned revision was extracted. See [the catalogue](../BookTheoremLibrary/README.md) for evidence boundaries.

| Exact predicate | Weaker or different observation | Meaning |
| --- | --- | --- |
| member(x,L) | adherent(x,L) | Point in closure. Supply closedLabel(L) for the conditional return. |
| commonWitness(A,B) | eachWitness(A,B) | Two nonempty sets. Inclusion A ⊆ B suffices to reuse a witness. |
| commonSubsequence(A,B) | eachSubsequence(A,B) | Sets of admissible subsequences. Indices are abstract IDs. |
| subset(A,B) | meets(A,B) | Nonempty intersection alone loses containment. |
| equivalent(A,B) | implies(A,B) | A,B denote truth sets. Check the converse. |
| originalOpen(U,C) | weakOpen(U,C) | C identifies a topology pair. Supply originalFiner(C), written original ≤ weak in Lean. |
| inModel(U,C) | external(U,C) | Check membership in the designated model independently. |
| avoidsClosure(x,C) | avoidsPoints(x,C) | Distinguish a prefix from its closure. |

Different names of the same sort suggest checking identity. They do not assert inequality. Models separate the indicated inference schema only. They do not satisfy every other premise by construction. A,B are unary predicates over the enumerated IDs. Closure and avoidance use the indiscrete topology with point 0 and set A. Context and extra-premise checks use uninterpreted predicates, without any assumed topology comparison or model theory. The independent pointwise checker re-evaluates bitmask witnesses, and BridgeIncidence checks the resulting packet. No model found means only that the bounded enumeration failed. [Repair](Repair.lean) proves conditional returns and a two-point negative control. No finite test here resolves an infinite lifting problem.

## Reproduction and measurements

```sh
node --test research/Bridge*.test.mjs
node research/next/ablate.mjs
lake env lean -DwarningAsError=true research/next/Repair.lean
lake env lean -DwarningAsError=true research/next/Replay.lean
node research/next/bench.mjs
```

The benchmark rewrites local results and Replay.lean. Inspect changes before committing. [Raw Lean output](lean-results.json) includes failed elaborations for transparency. Discovery deliberately includes an unsolved example. Lean may print sorryAx on failed declarations. These are excluded. Only a fresh process compiling explicit terms with warnings as errors and standard axiom checks counts. No search tactic is present in the replay. Every discovery method gets the same sources, 800000 heartbeats per declaration and 180 seconds per batch. Internal depth and accounting differ. The original uses broad retrieval. The new tactic and solve_by_elim receive the same 15 rules. No goal theorem, project import or endpoint shortcut was included. The reserved product goal was kept separate from development. This is a small targeted test, not a general speed comparison.

| Method | returnImage | patchUnion | Reserved product | Missing closedness | Discovery time, one local run |
| --- | --- | --- | --- | --- | ---: |
| Original | replayed | open | replayed | requests compact outer image | 61.59 s |
| Frontier | replayed | replayed | replayed | identifies closed inner image | 9.73 s |
| solve_by_elim, depth 6 | open | open | open | abstains | 56.53 s |

[Symbolic ablation](ablation.json) covers two regressions and seven adversarial requests. All nine kept their first outcome with each switch off. Disabling the ground edge index increased inspected edges from 10 to 29. Forward propagation left 38 expansions unchanged. Disabling checks removed seven warnings. The tests also compare the complete register and summary hashes to 2143b12. Runtime and RSS fields are diagnostic only.

## Automatic Mathlib selection

Use `by show_term bridge_discover` in a trusted file with the frontier runner. No rule list is required.

```sh
node research/BridgeProIntake.mjs --frontier-report research/next/Discover.lean
node research/next/discover.mjs
```

The tactic reuses the Mathlib index from the original search. It ranks explicit premise heads against the multiplicity of local facts, scores the shapes of the final two arguments and rewards same-relation premises that can bind fresh objects. For set order it also recognizes subset notation. Lean checks all applications. The first pass uses depth two and five candidates per task. The second uses depth six and twelve candidates. Both share a 512-unit budget. No fixed pool or answer theorem is passed to this mode.

[Local traces](discovery-results.json) cover a development regression. On the full input the engine selected Disjoint.mono and closure_minimal in 29 units. The missing-prefix run spent all 512 units, returning closure A ≤ U as a sufficient obligation. This is a candidate, without a minimality claim. The regression checks the extracted term against the separately compiled SharedReplay proof. The two names appear in the test oracle only. Generalization beyond these inputs is unmeasured.

## Independent transfer check

Run `node research/next/holdout.mjs` from the pinned Lake workspace. [Six frozen inputs](Holdout.lean) were written after 819d801, with no subsequent search tuning. Both tactics saw identical statements, Mathlib imports, no supplied rules and 800000 heartbeats per declaration. No final theorem was imported from this project. [Raw logs and standalone replays](holdout-results.json) include the deliberately nonzero discovery batches. Each positive term was recompiled with warnings as errors and inspected for axioms.

Both strategies replayed all five positives (closed preimage of an intersection, countable image of a union, density through two inclusions, preconnected image and open restriction). Both left Continuous g when only Continuous f was supplied. Automatic discovery used 13, 9, 10, 28 and 8 units respectively, and all 512 on the negative. This is evidence of transfer on elementary goals, with no observed advantage in proof count. These are now regression cases.
