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
