# Bridge incidence audit

This optional companion to [BridgeReformulation](BridgeReformulation.md) checks
whether replacement observations preserve a shared witness. It does not change
any legacy commands or schemas. All conclusions concern the finite input.

```sh
node research/BridgeIncidence.mjs research/BridgeIncidenceExamples/P92.json
node research/BridgeIncidence.mjs research/BridgeIncidenceExamples/M460.json
node --test research/BridgeIncidence.test.mjs
```

Use a file, `-`, or no argument (stdin). The packet schema is
`bridge-incidence.v1`. Supply `points` (candidate IDs) and nonempty `rows`.
Each row has a unique `id` and `actual` (the candidates meeting the original
requirement). Optionally supply `proxy` on every row (a superset of its actual
incidences) and `steps` (an ordered list of records with `id` and `hits`).
Steps can represent successive ranks or distinct simultaneous requirements.
Nesting is reported, not enforced. Partial step data are not treated as a
global sampled result. Unknown IDs, duplicates and malformed proxies fail
explicitly. Up to 256 candidate IDs, 256 rows, 256 steps per row, 4096 steps
total, and 4 MiB of JSON input are accepted.

## What the outputs certify

- `actual`: one minimum-cardinality set that hits the actual requirement of
  every row. An empty requirement yields `impossible`, with its ID.
- `proxy`: the same computation on the supplied supersets.
  `proxyWitnessMissesActual` lists rows missed by that specific witness.
- `sampled.perStep`: one set hitting each recorded step on each row. The
  selected member can differ from step to step within a row.
- `sampled.consistentWithinRow`: the requirement for each row is the
  intersection of its steps. One selected member must serve the entire row;
  different rows may use different members of the selected set.
- Per-row diagnostics show added proxy incidences, how the sampled intersection
  differs from the actual set, and the first adjacent pair that fails nesting.

If the remaining unhit rows are R and U is one of them, a transversal must
choose some x in U. For each choice of x, remove exactly the rows containing x
and solve the strictly smaller instance. This gives the exact minimum by
induction, starting with the empty family; a nonempty family of nonempty rows
always has a transversal (the union of the rows). The implementation memoizes
remaining-row states. If `maxStates` is exceeded (default 10,000 per solve,
maximum 100,000), it returns `budget-exhausted`, a feasible greedy witness and
a null minimum. The search is exponential in the worst case.

## Research controls

**P92.** The packet distinguishes actual lift-limit membership, a supplied
larger proxy, and finitely many nested ranks. The proxy and the sampled ranks
each allow the single point c; the actual data require two points. The proxy
simulates loss of incidence information when enlarging lift-limit sets. A
nonclosed lift-limit set cannot literally be represented by the closure of a
subset of a finite Hausdorff fiber. This is an incidence control, not a map or
a counterexample to P92.

**m460.** A block may meet a whole-carrier observation at label a and a
pseudoneighborhood observation at label b, yet meet neither jointly at a
single label. Per-step coverage and simultaneous coverage are reported
separately. The test does not build an omega-one family of blocks or a
topology and does not settle m460.

For both controls, the checked-in result JSON is replayed through the CLI.
An independent exhaustive subset oracle checks optimality across 600 seeded
small instances. Neither a surviving finite witness nor a finite truncation
certifies an infinite-rank or topological claim; that still needs a recovery
proof with the original hypotheses.

## Lean specification

`BridgeIncidenceCertificate.lean` checks transfer from actual to proxy
incidences, the split into one chosen point and remaining unhit rows, and a
two-label counterexample to interchanging the quantifiers. Checked with Lean
4.19.0 and warnings as errors; dependencies are at most Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`. It specifies the logical
core, not the JavaScript executable or the topology of either problem.

```sh
lake env lean -DwarningAsError=true research/BridgeIncidenceCertificate.lean
```

This module is also built into the normal
[cohort intake](BridgeProIntake.md) and [prose reader](BridgeCompositional.md).
The standalone entry point remains available.
