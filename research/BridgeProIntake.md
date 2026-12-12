# Use the bridge detector on the Pro's fifty-question cohort

```sh
node research/BridgeProIntake.mjs --summary
node research/BridgeProIntake.mjs > /tmp/bridge-pro-traces.json
node --test research/BridgeProIntake.test.mjs research/BridgeCompositional.test.mjs research/BridgeScopedIntake.test.mjs
```

The runner loads the frozen [Pro register at cb55356](https://github.com/luiscnoguera/Topology-Open-Problems/blob/cb55356d29f14ac4530c8860436e05f0ff72899f/research/FiftyRecoveryRegister.json). The bundled fixture is a projection of its IDs, locations, statement paraphrases, search queries and handoff notes. All statement digests are checked. This is the exact cohort the Pro used, including P1001 (Lviv author-version Ch. 60 Q1.1) and excluding P49. It is not a replacement for the earlier chat list in which P49 appeared.

The one-command workflow integrates independently reported stages:

1. **Reviewed scope.** The 50 exact statements have 60 structured goal units, e.g. separate alternatives, directions, subcases, existence vs. consistency, or a prescribed proof method. These are human-reviewed intent records, not axioms or proofs. The original statement is preserved alongside them. Higher-order requests remain explicit rather than being forced into a mismatched implication.
2. **Raw-text and reviewed bridge search.** Run the compositional reader on the original wording and separately run the reviewed typed fixtures when available. Record both traces, including missing premises and whether the route targets only a part or a special case. Neither mode promotes a route to an audited mathematical proof.
3. **Bidirectional catalogue search.** Run the original premise and goal queries through the real local catalogue (100 total), whether or not there is a bridge. A lexical hit, even if its declaration was audited in its own source, is not evidence that it applies to any target in this cohort. Earlier handoff notes are labelled as earlier work.

## Replay result

| Measurement | Count |
| --- | ---: |
| Exact problems admitted to the workflow | 50 |
| Reviewed goal units | 60 |
| Raw prose parsed without a prepared translation | 9 |
| Raw prose rows with at least one route (including conditional or partial) | 6 |
| Distinct problems with at least one route across both entry modes | 20 |
| Problems without an executable route to report | 30 |
| Catalogue calls | 100 |
| New Lean replays / new problem closures | 0 / 0 |

P58/P59's existing derived classifications are preserved as prior evidence, not counted as routes found by this run. P88/P89 now yield the published subcases under paracompactness and sigma-local finiteness, respectively, as stated on printed p.26. Neither extra premise is inferred from the original question. P85 can now use the Foged direction reported on printed p.25, which isolates the need for a sigma-HCP k-network. None of this claims free-text coverage for the remaining 41 or proof coverage for the 30 without routes.

## P86 reverse direction

The implication from a closed image of a g-metrizable space to having a sigma-HCP k-network is attributed to Tanaka [71] by [Liu and Tanaka, printed p.26](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=39). To recover the other property of this direction, use the author's definition on printed p.25. In a g-metrizable source, the weak base is a countable union of locally finite families. Each point belongs to only countably many of these sets, so its assigned weak-base family, whose members contain the point, is countable. Thus the source is weakly first-countable and sequential: if a set fails the weak-base openness test at a point in it, choosing points outside that set in successively smaller finite intersections of the assigned sets gives a sequence converging to that point. A continuous closed surjection is quotient, and a quotient of a sequential space is sequential: the preimage of a sequentially closed set is sequentially closed, then closed, hence the target set is closed by the quotient property. A sequential space is a k-space because a convergent sequence together with its limit is compact. This recovers both conclusions of **one direction**, not the converse of P86. It is a written recovery with a cited prerequisite, not a new Lean certificate.

## Integrated incidence diagnostics

The ordinary full-cohort command replays the reviewed P92 finite control and
adds an `incidenceAudit` to that row. It records which test is weakened and
what remains to be proved. The JSON summary, catalogue requests, existing
fields, route statuses and proof counts are unchanged. No flag is needed.

Run the same command with a [finite incidence packet](BridgeIncidence.md) as
its input file to analyze new incidence data directly:

```sh
node research/BridgeProIntake.mjs research/BridgeIncidenceExamples/P92.json
```

A validated cohort row can also carry an `incidence` packet; results are
reported separately as `providedIncidenceAudit`. Neither finite layer
discharges a topological premise.

The standard catalogue also searches the pinned Mathlib and project supplement
described in [BookTheoremLibrary](BookTheoremLibrary/README.md). The runner
batches both directions for every row into one catalogue process; entries and
theorem types retrieved from it remain lexical suggestions.

## Goal-directed Lean proof search

The original intake and `--summary` are unchanged. When a subgoal has been
written as a Lean type, the same entry point can search for a proof:

```sh
# Run from a Lake workspace with cached Mathlib for Lean 4.19.0.
node /path/to/Topology-Open-Problems/research/BridgeProIntake.mjs \
  --lean-goal /path/to/trusted-goals.lean
```

Use only trusted local Lean files: this command compiles Lean code and must
not feed manuscripts, retrieved records or arbitrary remote text to Lean.
The file is appended to the built-in Mathlib imports. Give the exact
hypotheses and the conclusion, then use `by show_term bridge_search`:

```lean
open Set
theorem connected_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (hs : IsConnected s) (hc : Continuous f) :
    IsConnected (f '' s) := by show_term bridge_search
#print axioms connected_image
```

The search reads the actual elaborated conclusion and considers imported
theorems from selected Mathlib topology, analysis, order, set and logic
modules. It ranks theorems with the same result head using overlap of result
constants and the heads of the local hypotheses. Rank is a heuristic; Lean
must actually match the spaces, maps and sets and discharge every premise.
It retains the single-theorem and reviewed-adapter fast paths. If they
fail, it indexes eligible Mathlib theorem conclusions and searches
backwards from **each newly generated premise**, not just the original
goal. Lean applies a candidate in a saved proof state and keeps the
remaining sibling goals on the same agenda. If choosing an intermediate
set or map fails downstream, the state is restored and the search can
try another choice. It can introduce binders, use local hypotheses, and
synthesize ordinary typeclass instances. Rule count, depth, branch
width and total attempts are bounded; a limit is not a mathematical
obstruction.

For example, the P42 subgoal

```lean
theorem seam_closed {X I : Type} [TopologicalSpace X] {A : I → Set X}
    (h : LocallyFinite A) : IsClosed (⋃ i, closure (A i)) :=
  by show_term bridge_search
```

can be solved in one invocation using `LocallyFinite.isClosed_iUnion`,
`LocallyFinite.closure`, and `isClosed_closure`. This is a proof of
the specified subgoal, not of P42. See the
[multi-step replay](BridgeGoalChainReplay.lean) and the
[scope/axiom controls](BridgeGoalChainControls.lean).

Successful proof terms must not contain unresolved metavariables or use
axioms (including those hidden in local let-values) outside `propext`, `Classical.choice`, and `Quot.sound`. A failed
search can report an actual obligation left by a Lean application; that is
only one possible next step and not a claim that the statement is false.
This mode deliberately requires a typed goal: it does not translate an
open problem from prose into Lean, and it does not import external preprint
claims into the trusted theorem environment.

[Trusted replay cases](BridgeGoalReplay.lean) include classical statements
and controls with missing assumptions or assumptions on the wrong object.

For the preceding version, on the same seven typed classical goals used in the lexical pilot, the
first five lexical hits gave two direct proofs. Conclusion-directed search
found six proofs: five used a single theorem and one composed
`IsConnected.image` with `Continuous.continuousOn`. In all six cases the
main theorem was ranked first. Two additional positive controls (density
under enlargement and compactness of a product) also passed, as did the
four negative controls. No claim of a solved open problem is made.

The generated [explicit proof terms](BridgeGoalProofTerms.lean) can be
compiled on their own with warnings as errors, without the search tactic:

```sh
lake env lean -DwarningAsError=true /path/to/research/BridgeGoalProofTerms.lean
```

### Multi-step replay

The previous revision left open premises on all six goals in
`BridgeGoalChainReplay.lean`. The new search constructs full terms with
2, 3, 3, 4, 5, and 5 theorem applications respectively (including the
conjunction constructor when used). The
[explicit proofs](BridgeGoalChainProofTerms.lean) can also be checked
without the tactic. The controls cover a missing premise on one side of
a conjunction, Hausdorffness on the wrong space, local finiteness of the
wrong family, a disconnected inclusion chain, and a local value hiding
a nonstandard axiom.

These are engineering fixtures, not a held-out success rate. An extra
true goal with three successive set inclusions and distractor inclusions
still exhausted the bounded search. The proofs do not depend on a
claim that the heuristic is complete.

The optional [frontier modes](next/README.md) report missing obligations, diagnose object mismatches and replay reviewed compositions. The existing commands above are unchanged.
