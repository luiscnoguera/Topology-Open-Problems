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

### P70: Sufficient conditions for real-harmonicity

- **Applications of compact-parameter recovery.** [Written sufficient conditions](../solved/P72-P73/README.md#related-sufficient-conditions-p70).
  - **Bridge.** Under the indicated compact-generation assumptions, greatest-splitting openness equals openness in the compact-open topology. Lean: [`compactly_generated_natural_eq`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/P72-P73/CompactParameterRecovery.lean#L55).
- This is a sufficient-condition result, not a new numbered closure.

### P76: When a fixed target detects consonance

- **Clopen-base domains.** A target with an open distinguishing two points detects consonance in this family; the universal converse uses a nonconsonant clopen-base witness. Lean: [`clopen_domain_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8918), [`clopen_universal_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8992). [Written proof](../solved/derived/RelationalCertificates/P76Clopen.md).
- **Completely regular domains.** A path with topologically distinguishable endpoints suffices for the detection equivalence. Lean: [`path_domain_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9404). [Written proof](../solved/derived/RelationalCertificates/P76ScalarMasks.md).
- **Universal T₁-domain target classification.** For all T₁ domains, a strict specialization pair in the target is necessary and sufficient (the simultaneous counterexample is non-Hausdorff). [Previously audited proof and scope](https://github.com/luiscnoguera/Topology-Open-Problems/blob/356efa5bb0437d94578ee604d71158e922bee98c/research/P76T1/README.md).
- **Metrizable and Tychonoff domains, exact universal target classification (Written; new Lean replay pending).** Universal detection of consonance by Z-consonance or Z-harmonicity on either domain class is equivalent to the existence of a path in Z with distinguishable endpoints. A single separable metrizable path-connected dissonant witness defeats every other target. [Proof](P76MetricPaths/README.md).
  - **Imported bridges:** [`path_domain_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9404), [`consonant_open_embedding`](../solved/derived/RelationalCertificates/RelationalCertificates.lean) and P74's [`generic_harmonic`](../solved/P74/Transfer.lean) evaluation argument.
  - **New written lemmas:** domain-retract preservation of consonance; real-chain preservation of open-membership for targets without distinguishing paths; singleton evaluation then gives harmonicity. The explicit planar spine contains an open region retracting onto the rational line. [Candidate Lean source, not certified](P76MetricPaths/Core.lean); [probe, not executed](P76MetricPaths/Probe.lean); [replay](P76MetricPaths/check.sh). The dissonance of Q is a published input, not a new formal result.
  - **Individual domains (Written):** for every path-connected completely regular Y, the P76 implication holds iff Y is consonant or Z admits a distinguishing path. The same holds for P74's implication. No published dissonant-witness premise is needed for this corollary. [Proof](P76MetricPaths/README.md#individual-domain-consequence).
- **Finite component interactions (Written, new candidate Lean source).** For every fixed Z including empty Z, a topological sum is Z-consonant iff all its finite subsums are Z-consonant; the same holds for ordinary consonance by P62–63. Singleton components do not suffice in general. For open path components and a target without distinguishing paths, piecewise singleton evaluation gives automatic Z-consonance. [Proof and adversarial examples](P76MetricPaths/Components.md). [Candidate finite-support and retract lemmas](P76MetricPaths/Components.lean); [candidate open-chain evaluation](P76MetricPaths/OpenPaths.lean).
- **Perfect clopen quotient condition (Written, new candidate Lean source).** A regular domain admitting a perfect surjection onto a clopen-base space is Z-consonant iff consonant for every fixed nonindiscrete Z. The empty/indiscrete target case reduces to consonance itself. The upper saturated observation compresses finite covers of compact fibres, allowing Z-consonance to descend; the archived clopen detector on the range and perfect inverse invariance of consonance return to the original domain. [Proof](P76MetricPaths/Components.md#6-return-to-the-actual-p76-a-structural-domain-condition), [candidate theorem perfect_clopen_detector](P76MetricPaths/PerfectRecovery.lean), [unexecuted probes](P76MetricPaths/ComponentProbe.lean), [replay](P76MetricPaths/check-components.sh). Non-open component control Q×[0,1]; noncompact-fibre control the previous planar spine. No detector execution or new formal certificate.
- **Local Scott lifts and relative proper cuts (Written; new Lean candidates).** For a continuous surjection, local Scott-neighborhood lifting along inverse image suffices for descent of Z-consonance; continuous open surjections and maps admitting continuous sections on an open cover meet it without compact fibres. For a regular domain, a cover by interiors of closed proper cuts suffices for ascent of consonance; finite selection before choosing the compact label set keeps the original test inside one proper carrier. Combined with the archived clopen detector, this yields C_Z(Y) iff C(Y) for every fixed nonindiscrete Z whenever the range has a clopen base and the two transport conditions hold. [Proof](P76MetricPaths/LocalRecovery.md); [candidate Lean kernels](P76MetricPaths/LocalRecovery.lean); [unexecuted probes](P76MetricPaths/LocalRecoveryProbe.lean); [replay](P76MetricPaths/check-local-recovery.sh).
  - **Two-sided proper-cut condition (Written only):** interiors of proper cuts cover Y and interiors of their images cover B. The same cuts construct local Scott lifts without assuming that q is open or locally split. Q×R is already outside every perfect clopen-base presentation, not merely outside the perfect-map hypothesis for the chosen projection. A folded convergent-sequence product gives a nonopen map without local sections satisfying both cut covers. [Proof and strictness examples](P76MetricPaths/LocalRecovery.md#31-a-single-two-sided-proper-cut-condition-without-openness-of-q). No new detector run or axiom certification.
- **Remaining:** general domains without a test-relative proper carrier or another recovery mechanism; general nonperfect component quotients and finite intercomponent compatibility are not classified.

### P80 and P81: Characterizations by maps

- **P80, real consonance.** The equality of compact-open and Isbell topologies is equivalent to existence of a return-patch presentation. Lean: [`P80_book`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/a600e04e989653ec0122a4045ac35fba1471cfe6/research/P80ReturnPatches.lean#L366). [Written proof and audit](https://github.com/luiscnoguera/Topology-Open-Problems/blob/a600e04e989653ec0122a4045ac35fba1471cfe6/research/P80ReturnPatches.md).
  - **Bridge.** The return-cover condition is equivalent to compactness of the patch image. Lean: [`returnCover_iff_image_compact`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/a600e04e989653ec0122a4045ac35fba1471cfe6/research/P80ReturnPatches.lean#L26).
  - **Existing starting point (written): the top profile suffices.** It is enough to recover compact witnesses for Scott neighborhoods at the total open set (X); the cozero cutoff argument recovers the local tests. [Proof in §8 of the return-patch manuscript](https://github.com/luiscnoguera/Topology-Open-Problems/blob/a600e04e989653ec0122a4045ac35fba1471cfe6/research/P80ReturnPatches.md#8-further-written-simplification-a-single-top-profile-is-sufficient). This is weaker than requiring the global profile embedding and is separate from the Lean theorem above.
  - **New route: finite selections from covers, starting at (X) (not yet certified).** Investigate a rule that selects finitely many members of each relevant cover, in place of testing all Scott-open families explicitly. The open step is to specify which covers and what compatibility the rule requires, then show how selections starting only at (X) recover every open test needed by the top-profile criterion. Prove both directions: recovery of the existing criterion from the rule, and construction of the rule from the criterion. The interrupted investigation did not provide a verified equivalence or a new Lean declaration.
- **P81, real concordance.** The equality of Isbell and greatest splitting topologies is equivalent to existence of a rectangle-certificate presentation. Lean: [`P81_book`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/b3d100041aaa4d353b7755f62960898fe20ca5e0/research/P81RectangleTransfers.lean#L211). [Written proof and audit](https://github.com/luiscnoguera/Topology-Open-Problems/blob/b3d100041aaa4d353b7755f62960898fe20ca5e0/research/P81RectangleTransfers.md).
  - **Bridge from [P53](../solved/P53/README.md).** For a continuous surjection from a discrete source, the patch step recovers the target's rectangular step. Lean: [`patch_step_discrete`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/b3d100041aaa4d353b7755f62960898fe20ca5e0/research/P81RectangleTransfers.lean#L79).
- **Status:** integrated certificate characterizations; kept here as review candidates, not listed as project closures. The manuscripts distinguish these certificates from independent structural or classical map characterizations.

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
- **Remaining:** eliminate the positive boundary or obtain a cardinal bound by another route. The formal links above are local lemmas, not an audit of the set-theoretic reduction.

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
- **Remaining:** closure in arbitrary dimension without added assumptions.

## Adding a result

List it under the original problem, with its exact scope. Link its written proof and, for each certified statement, the Lean declaration beside the statement. Link reused results as children or cross-references. Keep failed routes only when a proved obstruction explains what they rule out. To promote a result to the front page, verify that it answers the original question rather than an auxiliary lemma or a restricted case.
