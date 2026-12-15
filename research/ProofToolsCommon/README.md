# Common research strategy using the existing Proof Tools

Luis Noguera research program, 2026-12-15. Snapshot [5364ebe](https://github.com/luiscnoguera/Topology-Open-Problems/commit/5364ebe2e749b2cc5d3155a88ffc439de88ca293). This is a research workflow and crosswalk, not a new proof tool or a universal proof. Primary mathematical source: [PROOF-TOOLS.md](../../PROOF-TOOLS.md), which reports 136 tool groups. The [existing common certificate framework](../common-certificate-framework.md) and [elementary difference tree](../EquivariantProfileRecovery/POSSIBILITY-TREE.md) are retained, not replaced. The bridge detector is optional for precise Lean obligations; it is not the source of mathematical strategies.

## Common interface

For each exact problem retain the original quantified statement, hypotheses, and target witness. A route consists of a reduction from original hypotheses to a representation; an existing proof step on that representation; a reconstruction that satisfies the original target; and a check of every topological/cardinal hypothesis. For a negative route construct a legal original object and transport a certified obstruction back. Every step must use the same witness and preserve the quantifier dependencies. An unsuccessful route is recorded with the first missing obligation, not declared impossible unless a counterexample proves that.

The six operations are separation, compression, reconstruction, composition, obstruction and globalization. They describe jobs of existing tools rather than six new mathematical axioms. Combine tools across chapters only where the output of one proves the actual input of the next. For positive transfers test the weakest sufficient premises; for negative transfers look for a finite obstruction, then prove realizability and persistence at the required infinite scale. Never treat compactness or a countable-base argument as automatic for arbitrary spaces.

## Full inventory routing

[Route matrix](ROUTES.tsv) contains all 1224 unresolved-at-snapshot numbered marginals exactly once across 10 route families and 67 chapters. There are 5343 candidate references to existing tools, validated against the index anchors. This is a coarse chapter-based assignment, **not** a semantic proof search on all 1224 statements. Every unexamined row is explicitly marked as routing only. Unnumbered supplements are outside this numbered matrix. The public resolution ledger is unchanged.

### order — 91 entries
- [Recovering an ordered branch space from scalar coordinates](../../PROOF-TOOLS.md#recovering-an-ordered-branch-space-from-scalar-coordinates)
- [Detecting the off-diagonal with countable cuts](../../PROOF-TOOLS.md#detecting-the-off-diagonal-with-countable-cuts)
- [Removing countable boundary exceptions in an order](../../PROOF-TOOLS.md#removing-countable-boundary-exceptions-in-an-order)
- [Using a well-founded tree of finite core witnesses](../../PROOF-TOOLS.md#using-a-well-founded-tree-of-finite-core-witnesses)

Gate: Check order convexity, local versus global cardinal bound, and preservation of separation.

### cover — 210 entries
- [Writing selection principles as membership matrices](../../PROOF-TOOLS.md#writing-selection-principles-as-membership-matrices)
- [Turning star-covering tests into relational composition](../../PROOF-TOOLS.md#turning-star-covering-tests-into-relational-composition)
- [Allocating finite traces in disjoint blocks](../../PROOF-TOOLS.md#allocating-finite-traces-in-disjoint-blocks)
- [Getting a point-finite refinement from increasing closed sets](../../PROOF-TOOLS.md#getting-a-point-finite-refinement-from-increasing-closed-sets)

Gate: Preserve cover type, quantifier order and shared witness; do not interchange finite and countable choices.

### function — 106 entries
- [Factoring a continuous linear functional through finitely many evaluations](../../PROOF-TOOLS.md#factoring-a-continuous-linear-functional-through-finitely-many-evaluations)
- [Keeping only sensitive coordinates](../../PROOF-TOOLS.md#keeping-only-sensitive-coordinates)
- [Recovering opens with two-point observers and forcing fiber symmetry](../../PROOF-TOOLS.md#recovering-opens-with-two-point-observers-and-forcing-fiber-symmetry)
- [Reading scalar extensions from weighted cut metrics](../../PROOF-TOOLS.md#reading-scalar-extensions-from-weighted-cut-metrics)

Gate: Check the precise function-space topology, domain, codomain, and whether a finite evaluation really determines the witness.

### set — 59 entries
- [Distinguishing ultrafilters by a set and its complement](../../PROOF-TOOLS.md#distinguishing-ultrafilters-by-a-set-and-its-complement)
- [Keeping all finite Boolean patterns independent](../../PROOF-TOOLS.md#keeping-all-finite-boolean-patterns-independent)
- [Building one finite-depth forest of convergence witnesses](../../PROOF-TOOLS.md#building-one-finite-depth-forest-of-convergence-witnesses)
- [Flattening two sequential closures by finite traces](../../PROOF-TOOLS.md#flattening-two-sequential-closures-by-finite-traces)

Gate: Require infinite restriction stability and the correct cardinal/consistency assumptions; finite patterns alone cannot certify an infinite object.

### continuum — 264 entries
- [Recovering continuous maps from finite tables](../../PROOF-TOOLS.md#recovering-continuous-maps-from-finite-tables)
- [Reconstructing a dendrite map from marked cuts](../../PROOF-TOOLS.md#reconstructing-a-dendrite-map-from-marked-cuts)
- [Recovering a finite branch skeleton from maps in both directions](../../PROOF-TOOLS.md#recovering-a-finite-branch-skeleton-from-maps-in-both-directions)
- [Reconstructing finite subsets from inverse-limit coordinates](../../PROOF-TOOLS.md#reconstructing-finite-subsets-from-inverse-limit-coordinates)
- [Keeping a primitive cohomology class in a cyclic cover](../../PROOF-TOOLS.md#keeping-a-primitive-cohomology-class-in-a-cyclic-cover)

Gate: Preserve connectedness, exact map class, compactness, and compatibility of all levels; do not assume arbitrary continua are dendrites.

### group — 198 entries
- [Recovering uniform witnesses from conjugation-invariant neighborhoods](../../PROOF-TOOLS.md#recovering-uniform-witnesses-from-conjugation-invariant-neighborhoods)
- [Recovering character topologies through annihilators and restricted kernels](../../PROOF-TOOLS.md#recovering-character-topologies-through-annihilators-and-restricted-kernels)
- [Detecting an element invisible to all finite quotients](../../PROOF-TOOLS.md#detecting-an-element-invisible-to-all-finite-quotients)
- [Calibrating and completing free groups with two-letter differences](../../PROOF-TOOLS.md#calibrating-and-completing-free-groups-with-two-letter-differences)
- [Recovering extremal compactifications from their canonical action](../../PROOF-TOOLS.md#recovering-extremal-compactifications-from-their-canonical-action)

Gate: Preserve joint continuity, the side of the uniformity, noncommutative information and group actions; distinguish precompact from complete.

### dynamics — 38 entries
- [Recovering one presentation from return patches and colored rectangles](../../PROOF-TOOLS.md#recovering-one-presentation-from-return-patches-and-colored-rectangles)
- [Moving along suspension roofs with the same return dynamics](../../PROOF-TOOLS.md#moving-along-suspension-roofs-with-the-same-return-dynamics)
- [Recovering periodicity obstructions from winding numbers](../../PROOF-TOOLS.md#recovering-periodicity-obstructions-from-winding-numbers)
- [Recovering polyhedral shape by selective time reversal](../../PROOF-TOOLS.md#recovering-polyhedral-shape-by-selective-time-reversal)

Gate: Check time direction, invariant set, orbit versus conjugacy, and compatibility with return maps.

### dimension — 187 entries
- [Preserving a finite cover under perturbation and measuring distance to a prefix](../../PROOF-TOOLS.md#preserving-a-finite-cover-under-perturbation-and-measuring-distance-to-a-prefix)
- [Detecting a Cartesian factor with local homology](../../PROOF-TOOLS.md#detecting-a-cartesian-factor-with-local-homology)
- [Deleting lower-rank boundaries](../../PROOF-TOOLS.md#deleting-lower-rank-boundaries)
- [Reindexing coarse covers with one scale budget per stage](../../PROOF-TOOLS.md#reindexing-coarse-covers-with-one-scale-budget-per-stage)

Gate: Keep dimension notion fixed; finite-stage data do not imply uniform control or countable-sum preservation.

### mixed — 68 entries
- [Detecting the off-diagonal with countable cuts](../../PROOF-TOOLS.md#detecting-the-off-diagonal-with-countable-cuts)
- [Recovering pseudocompactness from common rectangular hits](../../PROOF-TOOLS.md#recovering-pseudocompactness-from-common-rectangular-hits)
- [Transporting compact closure through a map](../../PROOF-TOOLS.md#transporting-compact-closure-through-a-map)
- [Comparing fixed-target tests with local compactness conditions](../../PROOF-TOOLS.md#comparing-fixed-target-tests-with-local-compactness-conditions)

Gate: Read the exact statement before choosing any route; chapter title is not specific enough.

### relations — 3 entries
- [Composing adjacent edges in a Stone space](../../PROOF-TOOLS.md#composing-adjacent-edges-in-a-stone-space)
- [Using chromatic number and parity to control edge composition](../../PROOF-TOOLS.md#using-chromatic-number-and-parity-to-control-edge-composition)
- [Connecting through anchors and retaining partition data](../../PROOF-TOOLS.md#connecting-through-anchors-and-retaining-partition-data)
- [Reading one-sided functions from closed proximity pairs](../../PROOF-TOOLS.md#reading-one-sided-functions-from-closed-proximity-pairs)

Gate: Check filter versus relation, strict inclusion, infinite closure and symmetry; finite models cannot exclude nonprincipal behavior.

## First exact cross-family test

[Dimension power and projection reflection](DIMENSION-PROJECTION.md) checks the original m1573, m1574 and m1576 statements visually (draft PDF pp. 732–733). It combines closed-layer recovery, power obstructions, finite coordinate support and cover incidence. The sigma-compact power formula eliminates a whole class of potential counterexamples to m1573/m1574; the projection theorem removes closedness if hereditary Lindelofness replaces ordinary Lindelofness. All remain partial at original scope. There is also an exact numerical negative control showing that dimension subadditivity alone cannot decide either power question. No new count, no new Lean audit.

## Research loop

1. Select two previously checked solution manuscripts with the same decisive operation. Read their complete proof, not just the name of the tool.
2. Check original question and definitions at its locator. Split it into explicit logical obligations, including reverse implications and consistency directions.
3. Attempt construction and counterexample in parallel: first finite/canonical reduction, then composition or rank obstruction, then a change of carrier. Run finite regressions only where the representation is mathematically justified.
4. If an obligation fails, try to weaken it, or select a second tool that supplies exactly that obligation. Record a concrete failed condition and abandon repeated unproductive variants.
5. Only after an exact original answer, check literature, attribute inputs, formalize the decisive kernel or more, and independently audit Lean. Synchronize main without altering unrelated work. Never promote a routing match or a special case into the count.

The existing detector may help with step 5 or a typed intermediate obligation, using its frozen revision and replay policy; it is not used in this first written test.

## Expanded all-tool screening

Snapshot 5364ebe2e749b2cc5d3155a88ffc439de88ca293: all 136 index entries crossed with all 1,224 pending numbered marginals, 166,464 scored pairs. Threshold 4 retains 6,721, covering 985 marginals; 239 have no retained score. See [ranked inventory](ALL-TOOLS-RANK.tsv), [retained tool pairs](ALL-TOOLS-CANDIDATES.tsv), [reproducible Node script](all_tools_rank.mjs), [ten exact attempts](TOP-TEN.md), and [finite regression script](top_ten_checks.py). Metadata proximity and chapter-title token overlap are only screening signals. The full book was not available to the local execution environment, so this is not a statement-level exhaustive proof search, nor a calibrated success probability. All ten top-ranked questions are attempted in the written report. No new audit or main ledger change.

## Adaptive round 2

[Ranking](ROUND-2-RANK.tsv) · [Ten attempts and written transfers](ROUND-2.md) · [Exact regression](round2_checks.py). Excludes 13 previously attempted items from scheduling, reuses all-tool matrix, boosts proximity to five useful prior results. Three direct external answers (m733, m734, m737); seven partial/blocked routes. 309,031 finite checks. No new full formal audit.
