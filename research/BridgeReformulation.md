# Experimental bridge reformulation and recovery checker

The existing detector searches for a theorem chain **after** a statement has been represented by typed predicates. This optional companion works on the preceding question: what information does a proposed representation retain, and what would be needed to recover the original decision? It adds a separate CLI and does not change the detector, catalogue, frozen questions, or trace schema.

## Run

From the repository root, with Node.js:

```sh
node research/BridgeReformulation.mjs research/BridgeReformulationExamples.json
node --test research/BridgeReformulation.test.mjs
```

The CLI also accepts `-` to read the packet from stdin. It emits one JSON document to stdout, or an error on stderr and a nonzero exit status. Input is limited to 1 MiB. Each packet has schema `bridge-reformulation.v1` and a `cases` array with distinct IDs.

| Mode | Input | Output | What it does not show |
|---|---|---|---|
| `suggest` | Exact statement or explicitly scoped subgoal, plus reviewed signals with provenance | Candidate change, information retained, next lemma, recovery direction, and proof precedents; abstains without complete cues | It does not parse arbitrary prose, validate the provenance assertions, invent a completed proof or call a model |
| `quotient` | Finite witness rows with decisions or distinct IDs, observations to keep, and up to 16 candidate observations with positive integer costs | First collision, a pair that no supplied repair separates if one exists, or a cheapest repair and exact lookup table on realized codes | It does not show that the finite witnesses exhaust the general problem, or that the new observations meet topological constraints |
| `saturation` | Finite list of initial facts, named rules, and goals | Facts after one round, least fixed point, and first round and a dependency certificate for each derived goal | “Not derived” is relative to the supplied rules, not a proof of impossibility. The finite run does not establish stabilization in an infinite setting |

The suggestion cards implement five distinct starting points: repair quotient fibers, keep only essential incidences, look for a small complete certificate, distinguish a single step from saturation, and preserve the premises while breaking the conclusion. A card matches reviewed tags, not a book ID or keyword found in a proof. The output always marks suggested obligations as unproved. For example use `projection` and `indistinguishable-witnesses` to request a fiber-repair route, or `finite-covers` and `point-countability` for the essential-incidence route. The full CLI packet examples show how to supply source text for a cue.

## Why the finite checks are exact in their stated scope

For initial observations q on witness rows, a decision h can be recovered on **realized** codes if and only if rows with equal q have equal h. Thus each conflicting pair in one fiber gives a constraint: the extra observations must include at least one that distinguishes that pair. A conflicting pair with no allowed distinguishing observation certifies that the proposed list of observations cannot repair the encoding. The exact minimum-cost search branches on an uncovered constraint and tries each observation that hits it. Because costs are positive, a feasible set needs no additional observations to improve its cost. Ties prefer fewer observations, then lexicographically smaller names. The module rechecks the final lookup table against every supplied row independently of the search. In `separate` mode h is the row identifier; in `decision` mode different rows may legitimately have the same answer.

For finite rules, a round may use only facts available at the start of that round. A goal recorded in round r therefore has a derivation of depth r and no earlier derivation in the rule set. A stabilized set is closed under every rule; induction shows it lies in every rule-closed set containing the seeds. Cycles without a seed cannot create facts. Iteration has its own output and never silently upgrades a single-step result.

The [Lean specification](BridgeReformulationCertificate.lean) checks the factor-through-fibers equivalence, the disagreement-hitting equivalence, and the least-closed-bound facts for iteration. It does **not** verify the JavaScript executable, translate input into Lean, prove a book theorem, or identify a finite fixed point with an actual topology without a transfer proof.

```sh
lake env lean -DwarningAsError=true research/BridgeReformulationCertificate.lean
```

## Replays and limits

- **P20-shaped finite control:** real coordinates alone collapse two distinct witnesses in one fiber. Restoring the integer level repairs all supplied pairs at cost 1. This is a finite proxy for the known construction, not a rediscovery of its topology.
- **P1012-shaped finite control:** the corner is missing after one pass and reached in round 2. The two rules in the input are a reviewed skeleton of the known proof, not deductions about compacta.
- **P82/P83:** the reviewed cues produce candidate obligations; no result is inferred from the analogy.
- **Independent software test:** compare the optimal repair and failure status across 200 deterministically generated observation tables against an independent exhaustive pair oracle. Includes impossible and zero-repair cases. These are software controls, not a blind open-problem benchmark.
- **Legacy regression:** the stable 49 tests plus 10 new tests pass. Run both legacy entry points on the unmodified base and on this branch; compare the summary and full JSON byte for byte. The baseline includes the same 50 IDs and 100 catalogue calls. The module is never invoked implicitly.

Next research test: hand the experimental module a new statement with only reviewed input cues and no known proof trace; pre-register the decisive obstruction or use a blinded reviewer to judge it. Score each proposed transfer for applicability, new obligations found, and false positives. The current four examples are explanatory checks, not evidence that the tool can independently solve open problems.

### Recorded compatibility replay

Base: `8cfa48125b75a6ddf1d4eb98d6adde04cbb05b75`. Node v24.24.0. Before/after SHA-256 values matched:

| Stable command | SHA-256 |
|---|---|
| `node research/BridgeProIntake.mjs --summary` | `18359ecfeb3f09932a79eefb11e5ad4cc73866c4830aa0727209170f702eec63` |
| `node research/BridgeProIntake.mjs` (354,347 output bytes) | `b9f5ab130fd94b128567ea2fe701c8fd733397946696fc1fd80bdfc2c3d3d5ad` |

All four named Lean statements compiled with warnings as errors in Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Printed dependencies were subsets of `propext`, `Classical.choice` and `Quot.sound`.

For finite transversals, proxy incidences, and joint observation tests, see the optional [BridgeIncidence audit](BridgeIncidence.md).
