# Partial results and proof dependencies

Start with a book problem, then follow its proved cases, reductions, and counterexamples. Nested bullets show which proof steps support the parent result. Cross-links identify reused theorems. A **Lean** link opens the declaration named beside the statement; **Written** marks arguments not certified end to end. A counterexample to a proposed route does not refute the book problem.

This index collects the partial results formerly on the front page and substantial results from other project archives. It is not an inventory of all open questions. The [problem registry](../PROBLEMS.md) and [filtered inventory of the book](https://github.com/luiscnoguera/Topology-Open-Problems/tree/f13dc0d643c85beec17bde3c4a09825f37531a41/research/pending-inventory) serve that purpose; inclusion there does not establish that a problem is still open in the literature.

## Order and covering properties

### P28: Branch-space representations of real orders

- **Well-orders and their reverses.** Among nonempty orders in these families, the exceptions are $2,\omega,\omega^*$; the singleton uses the empty tree. Lean: [`wellorder_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8713), [`dual_wellorder_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8783). [Written proof](../solved/derived/RelationalCertificates/P28WellOrders.md).
  - **Bridge.** A monotone convex quotient and suitable fibers yield the representation. Lean: [`P28_convex_quotient`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L5411). Cofinal blocks use [`P28_cofinal_wellorder`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8454).
- **Finite sums of ordinal and reverse-ordinal blocks.** The same exclusions apply. Lean: [`P28_finite_onesided_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9048). [Written proof](../solved/derived/RelationalCertificates/P28FiniteMixedSums.md).
- **Countable real orders.** Representability is equivalent to being scattered and avoiding the three excluded order types (same singleton convention). Lean: [`P28_countable_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9853), under the stated decomposition hypotheses; [written crosswalk](../solved/derived/RelationalCertificates/P28CountableClassification.md) invokes the classical scattered-order decomposition.
  - **Scattered positive direction.** The integer-sum decomposition yields the classification on this family. Lean: [`P28_int_decomp_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9560); [written decomposition argument](../solved/derived/RelationalCertificates/P28Scattered.md).
- **Rigid Bernstein examples.** Some Bernstein sets admit two-level representations but no representation with all node orders countable. Lean: [`P28_rigid_uncountable`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9909) and [`no_countable_tree`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9953), for rigid carriers under the respective hypotheses. [Written existence and reconstruction](../solved/derived/RelationalCertificates/P28RigidBernstein.md).
- **Remaining:** arbitrary uncountable, non-scattered real orders.

### P34: Two-starcompactness and countable traces

- **Skeletal presentation case.** A skeletal compact product presentation lifts the countable traces of a dense feebly compact subspace. [Written proof](P34-gated-and-skeletal-quotients.md#A-sufficient-condition-using-the-actual-pseudocompact-subspace).
  - **Downstream bridge from P35.** Full countable traces give two-starcompactness in the product model. Lean: [`twoStar_of_trace`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L6687).
- **Obstruction.** Split compact quotients may lose a single coordinate prescription, and dense preimages may lose a countable prescription. [Written examples](P34-gated-and-skeletal-quotients.md).
- **Remaining:** the original question without the presentation condition.

### P42: Strict jumps in the star-refinement hierarchy

- **Level 3 versus 5/2.** A Tychonoff witness is 3-sr but not 5/2-sr. [Written construction](https://github.com/luiscnoguera/Topology-Open-Problems/blob/b4dbdcdcc9eed8cd7459843abe91748ff5cd59af/research/P42-strict-three.md).
  - **Proof kernels.** Under the stated covering condition, a locked class has closure with interior; the chosen block obstructs the two-step path. Lean: [`baire_vertical_lock`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/b4dbdcdcc9eed8cd7459843abe91748ff5cd59af/research/P42StrictThree.lean#L85), [`no_two_steps_for_avoided_block`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/b4dbdcdcc9eed8cd7459843abe91748ff5cd59af/research/P42StrictThree.lean#L55).
- **Remaining:** the jump to 7/2 and the higher classification.

## Function spaces and maps

### P76: Extensions beyond the sufficient-condition answer

- The book answer is now in [solved/P76](../solved/P76/README.md). An exhaustive classification of individual domain–target pairs is still not established.

### P80: Further strengthening beyond the book answer

- The [general return-patch characterization](../solved/P80/README.md) is a completed answer to the book's existence question. The [cover-tree version](https://github.com/luiscnoguera/Topology-Open-Problems/blob/85443a078f64792166e248653345b8a1e06a52d0/research/P80CoverSelection.md) gives an equivalent covering rule at the top profile, with a verified abstract Lean kernel. A characterization using a classical geometric map class is not claimed.

### P84: Closed countable-to-one metric presentations

- **Separable reformulation.** An address family satisfying open and sequential-limit recovery yields a closed, continuous, countable-to-one presentation; conversely, an embedded closed presentation gives valid addresses under the stated hypotheses. Lean: [`address_presentation`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/03515854d7a4f7375a9889dfd00a41d548255992/research/P84/P84HilbertAddresses.lean#L83), [`addresses_of_closed_map`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/03515854d7a4f7375a9889dfd00a41d548255992/research/P84/P84HilbertAddresses.lean#L106).
  - **Limit recovery.** For a Hausdorff Fréchet–Urysohn label space and metric address space, sequential address saturation is idempotent. Lean: [`hull_idempotent`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/03515854d7a4f7375a9889dfd00a41d548255992/research/P84/P84HilbertAddresses.lean#L250).
  - **Construction and limitations.** The locally compact-source case and the obstructions to universal closed charts and purely binary addresses are written results. [Manuscript and audit](https://github.com/luiscnoguera/Topology-Open-Problems/blob/03515854d7a4f7375a9889dfd00a41d548255992/research/P84/P84HilbertAddresses.md).
- **Remaining:** existence of suitable countable address sets in general, even in the separable formulation.

### P92: Open images of weakly first-countable spaces

- **Compact-case reduction.** Failure of a countable separating family gives a residual sequence of competing fibers; a diagonal selection retains actual finite intersections of variable-rank ranges. [Research source and formalization status](https://github.com/luiscnoguera/Topology-Open-Problems/commit/efd4104733f0e1d204e9591a7675653ca88ac9cb).
- **Remaining:** exclude the competing sequence or produce a counterexample for the original compact case.

## Compact spaces and cardinal bounds

### P365: Perfect compact products

- **Common-quotient obstruction.** If a product of compact Hausdorff spaces is perfect, any common Hausdorff quotient of its factors is metrizable. [Written argument](ch16-common-quotient-and-P28-cofinal.md).
  - **Bridge.** A continuous closed surjection reflects the $G_\delta$ property of a saturated set. Lean: [`closed_surjective_gdelta_iff`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8530).
- **Remaining:** the question under Woodin’s axiom (*); a nonmetrizable common quotient is not given.

### P374: Clopen sets in perfect compacta

- **Known-theorem reformulation.** A suitable closed subspace with uncountably many clopens is equivalent to one with a nonmetrizable zero-dimensional quotient. [Written crosswalk and attribution](P374-clopen-quotient.md).
  - **Bridge.** Countability of clopens is equivalent to second countability of the compact observation image. Lean: [`clopens_iff_image_secondCountable`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9257). The preceding closed-surjection lemma preserves perfectness.
- **Remaining:** the existence assertion under ((*)).

### m460: Cardinality of a separable Hausdorff space

- **External-model reduction.** Closed cuts transfer covered internal traces to the external candidates, but removing points need not remove their closure. [Written model and direct attack](https://github.com/luiscnoguera/Topology-Open-Problems/blob/0573cc6cab44e217adca2ee34f55e4129b8547d4/research/M460DirectRecovery.md).
  - **Positive boundary.** If a filter generator avoids a set but its closure meets every generator, its boundary still meets every generator, under the stated intersection property. Lean: [`positive_boundary`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/0573cc6cab44e217adca2ee34f55e4129b8547d4/research/M460Direct.lean#L50).
  - **Tail separation.** A closed carrier for a tail disjoint from a set containing the *closure* of the prefix separates their closures. Lean: [`prefix_tail_cut`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/0573cc6cab44e217adca2ee34f55e4129b8547d4/research/M460Direct.lean#L30).
  - **Compression.** Countable real contact and the stated cover-compression condition recover a common point in the closed envelopes. Lean: [`envelope_common_hit`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/0573cc6cab44e217adca2ee34f55e4129b8547d4/research/M460Direct.lean#L82).
- **Remaining:** select cuts preserving the fixed external point and making the new closure collision small at every countable limit, or cover the fixed row by at most $\omega_1$ model opens omitting that point. [Countable-limit and exact hull audit](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f411e271363b262e2b1ab77a7d97fa04b30c5ea1/research/M459M460Handoff.md) ([12 local declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49039621248)); [complete-accumulation approach](https://github.com/luiscnoguera/Topology-Open-Problems/blob/bdd0181ac8d51169bb5c3359cc0128b06d653fb0/research/M460CAPReflection.md) ([three local declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49048894489)). Neither branch proves the cardinal bound or supplies a counterexample to the book statement.

## Geometry, approximation, and extension constants

### P1010: Comparison of extension constants

- **Exact counterexample to equality.** The four-vertex, ten-point model has $\lambda=1$ and $\Lambda=15/14$. [Written proof](../solved/derived/P1010Equality/proof.md). Lean: [`P1010_counterexample`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/P1010Equality/P1010Simplex.lean#L1045), [`exact_kernel_constant`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/P1010Equality/P1010Simplex.lean#L1357).
  - **Sharp lower bound.** Any extension in the stated kernel model costs at least $15/14$. Lean: [`kernel_lower`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/P1010Equality/P1010Simplex.lean#L1021).
- **Remaining:** the original broader comparison.

### Chapter 49, Q5.6: SIPKP

- **Positive controlled cases.** Relative base and radius correction on regular Whitney bands. [Written plaque construction](Ch49-SIPKP-plaque-transport.md).
  - **Analytic bridges.** Parameter-dependent contraction gives a compatible transport, and a monotonicity margin controls the radial root shift. Lean: [`relative_transport`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/Ch49AdaptedCut.lean#L124), [`root_shift`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/Ch49AdaptedCut.lean#L30).
- **Obstruction.** Full intrinsic derivative control does not pass automatically to fixed-link sections. [Written counterexample and replacement target](Ch49-SIPKP-link-obstruction.md).
- **Remaining:** relative ambient extension on links at general depth.

### P1144: Filippov approximation of solution spaces

- **Scalar closure.** [Written argument using ordered barriers](P1144-ordered-barriers.md).
  - **Uniform shadow estimate.** A one-sided $2a$ barrier gap and an $a/10$ offset yield error at most $21a/10$. Lean: [`uniform_shadow`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/P1144OrderedBarriers.lean#L10).
- **Arbitrary dimension with additional control.** [Written gluing with bounded clock increments](P1144-moving-sections.md).
  - **Time control.** A common clock for finitely many compatible one-sided increment bounds. Lean: [`common_clock`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/P1144TransverseClocks.lean#L77).
- **Noncommuting invariant fibers.** The written Young-area argument glues local approximants on saturated covers for two-step group fibers with uniform time Hölder exponent above $1/2$. The threshold example refutes first-level transport recovery at $1/2$, not P1144. [Written theorem and control](https://github.com/luiscnoguera/Topology-Open-Problems/blob/086cee764c6c015e4e5730769a8c63cb83039146/research/P1144/YoungAreaRecovery.md) · [Lean algebra source](https://github.com/luiscnoguera/Topology-Open-Problems/blob/086cee764c6c015e4e5730769a8c63cb83039146/research/P1144AreaCore.lean).
- **Exact splicing with invariant labels.** On time-dependent saturated covers, complete fiber homeomorphisms glue without a time Hölder bound or a group law. [Written theorem](https://github.com/luiscnoguera/Topology-Open-Problems/blob/518b8b9bef88d2e2a8e8658d62b6f60ca4938640/research/P1144/InvariantClockSplicing.md) · [five Lean kernel declarations](https://github.com/luiscnoguera/Topology-Open-Problems/blob/518b8b9bef88d2e2a8e8658d62b6f60ca4938640/research/P1144InvariantClock.lean). The original problem does not supply a common invariant label.
- **Remaining:** choose a single compatible family of approximants for arbitrary local chart data without added assumptions. The planar routing criteria require a joint choice of windows and board that local closure alone has not supplied. [Latest dependency tree](https://github.com/luiscnoguera/Topology-Open-Problems/blob/086cee764c6c015e4e5730769a8c63cb83039146/research/P1144/README.md).

[Statement-by-statement promotion audit](PARTIAL-RESULTS-AUDIT.md).

## Adding a result

List it under the original problem, with its exact scope. Link its written proof and, for each certified statement, the Lean declaration beside the statement. Link reused results as children or cross-references. Keep failed routes only when a proved obstruction explains what they rule out. To promote a result to the front page, verify that it answers the original question rather than an auxiliary lemma or a restricted case.
