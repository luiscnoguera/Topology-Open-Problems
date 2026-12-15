# Partial results and proof dependencies

Start with a book problem, then follow its proved cases, reductions, and counterexamples. Nested bullets show which proof steps support the parent result. Cross-links identify reused theorems. A **Lean** link opens the declaration named beside the statement; **Written** marks arguments not certified end to end. A counterexample to a proposed route does not refute the book problem.

This index collects the partial results formerly on the front page and substantial results from other project archives. It is not an inventory of all open questions. The [problem registry](../PROBLEMS.md) and [filtered inventory of the book](https://github.com/luiscnoguera/Topology-Open-Problems/tree/f13dc0d643c85beec17bde3c4a09825f37531a41/research/pending-inventory) serve that purpose; inclusion there does not establish that a problem is still open in the literature.

## Order and covering properties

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
- **Obstruction.** Full intrinsic derivative control does not pass automatically to fixed-link sections. [Written counterexample and replacement target](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/Ch49-SIPKP-link-obstruction.md).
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

### 2026-12-13 closure pass

[Two-route obstacles for P60 and P48; next Baire-one candidate](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213.md). Both remain unresolved here. P25 paused at `bd8d54e`. Completed entries: [m1407](../solved/m1407/README.md), external negative result, and [m1414](../solved/m1414/README.md), complete credited nodec-space transfer. Neither changes the scope of earlier results.

- [Next closure pass](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213b.md): m1411 answered by countable-group embedding; P61 external theorem citation with proof caveat, m95 and m1412 pending exact bridges. P25 remains paused.

- [Closure pass c](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213c.md): five published Urysohn-group/metric answers; m1412, P48, P1010, m95 and P60 remain unresolved here.

- [Closure pass d](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213d.md): m1585 negative via audited diagonal compact-exhaustion transfer; m334 and m1586 exact literature answers; m1587 and m109 remain pending.

- [Closure pass e](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213e.md): five external decisions in Chapter 9; written compact-exhaustion specialization for m1587 and monothetic embedding observation for m1413; no general closure for either.

- [Closure pass f](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213f.md): exact external m1031; m1592 strong literature lead, m1580/m1591/m1593 recovery obligations not counted.

- [Closure pass g](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213g.md): m1591 closed negatively by a finite-fibre example, with five audited declarations; m1592 remains a bibliographic lead.

- [m1593](../solved/m1593/README.md) closed affirmatively: uniform compact-trace diagonal yields Frechet-Urysohn and first countability, then CF interiors; six audited declarations. See [pass g](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213g.md).

- [m1588 obstruction](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213g.md#next-candidate-m1588-not-counted): the point-infinite-to-singleton intersection step of Lin's decomposition argument fails for arbitrary carrier networks; HCP selection proves countably compact finiteness but does not yet produce a sigma-closed-discrete exceptional set. No closure counted.

- [Pass h](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213h.md): m1590 affirmative, vertical traces and compact carrier recovery; five integrated declarations and two detector replays.

- [Pass h, m1588 and m1589](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213h.md): closed exceptional incidence layers without a tightness bound; global sigma-closed-discrete recovery remains missing. m1589 requires discrete closed refinements retaining countably compact carriers. No further marginal counted.

- [Pass i](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213i.md): five exact Chapter 6 external answers; m129 generic-fibre approach and remaining m1588 carrier obligation.

- [m129](../solved/m129/README.md) affirmative and audited; [m143](../solved/m143/README.md) exact draft external with printed-extract variant addressed. [Pass i](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213i.md).

- [Pass j](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213j.md): m135–m138 precise remaining obligations; m141 and m142 closed with a shared audited kernel; m144 written upward absoluteness argument on a separate research branch, not counted pending audit.


- [2026-12-13 pass k](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213k.md): external closures m177 and m179; m168 and m178 scope boundaries; [m117](../solved/m117/README.md) subsequently audited and integrated as an affirmative answer.

- [Pass l](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213l.md): m144 integrated with audited core and detector; dense metrizability for compact finite-carrier spaces; m116/m118 shared obstruction; m108 relative-consistency literature.

- [Pass m](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213m.md): m116/m118 integrated; the delayed two-channel tail-oscillation construction resolves the domination obstruction from pass l. Extra anchored-series audit completed (49163557587).

- [Pass n](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213n.md): five external Chapter 62 answers; m1452–m1456 integrated with a shared full ambient Hausdorff-spectrum proof and audited dimension kernels; the open-ended clauses concern global dimension values.

- [Pass o](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213o.md): m1463 affirmative via uniform compact slices, audited; m1451 negative total-volume consequence of published theorems; remaining m1464–m1468 scope boundaries.

- [m1458](M1458-FinitelyGenerated.md): only trivial group in the finitely generated case; full countable-group classification remains open here. [m1451 independent reconstruction](../solved/m1451/FiniteSeparation.md), two Lean kernels and one detector replay, no recount.

- [Pass p](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213p.md): m1461 local finite trace criterion and canonical beta N parameter, integrated after successful independent Lean kernel audit; m1451 and m1463 preserved without recounting.

- [Pass q](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213q.md): m1464 integrated; full-function local oscillation criterion and separable case of m1465, general metrizability not proved.

- [Pass r](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213r.md): exact external answers m1480, m1485, m1488; m1465 realcompact case and m1477 first-clause five-element lower bound, not counted.

- [Pass s](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213s.md): m1476 integrated, fixed null carrier plus interval and Borel obstruction. [m1477 fixed-cardinal bounds](M1477-FixedCardinal.md): three to five for countable spaces, not counted as full closure.

- [Pass t](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213t.md): m1477 unrestricted minimum five and countable minimum three, integrated under Our solutions as exact answers to clauses, without counting the arbitrary-cardinal marginal. Four audited Lean kernels plus automatic replay.

- [Pass u](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213u.md): m1474 integrated as a structural answer; local powerset orders and Cantor-free cofinality > c. Other universality questions and uncountable m1477 not inferred.

- [Pass v](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213v.md): m1472–m1473 padding transfer and quotient obstruction; m1475 higher-cardinal completely metrizable subclass. Written project proofs, no fresh Lean audit; no full marginal added.

- [Pass w](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213w.md): m1475 extended to every Hausdorff space of infinite weight lambda and cardinality 2^lambda by closed graph cores. Full arbitrary-space classification still open in this project; new formal audit not yet confirmed.

- [Pass w](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213w.md): exact published m1597 and m1604; m1605 subsequently [completed](../solved/m1605/README.md) with corrected provenance. [m1603](../solved/m1603/README.md) and [m1606](../solved/m1606/README.md) are also complete written results.

- [Finite-remainder action and network refinement](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/next-closures-20261213-action-network.md): m1495 exact compact Hausdorff finite-derived-set variant, both audit jobs passed; m1475 graph-core audit confirmed and network extension. Both are project proofs, not external-only or full marginal closures.

- [m1602](M1602-Rank.md) — all fixed-rank representation and twisted homology tests stabilize uniformly. The unrestricted sequence question remains open here.

- [P25 / m24](P25-FiniteWalks.md) · Finite walks with uniform alternation bounds recover a connected order directly. Simultaneous bounds under elementary projections remain open.

- [Chapter 9 m245 and m270](Selection-audit.md) · CH obstruction to Borel additivity and negative answers to the five τ-source clauses only. Both marginals remain pending.

- [Scope checks](Compact-trace-audit.md) · m168 without regularity and the unrestricted tactic problems m204–m206 remain in the queue. P25 still requires simultaneous alternation bounds.

## Chapter 52 · Operators on C(K)

Literature decisions [m1162](../solved/m1162/README.md), [m1163](../solved/m1163/README.md), [m1164](../solved/m1164/README.md). [m1168](../solved/m1168/README.md) adds a simultaneous trace theorem to the published answer. [Audit m1168-01](../solved/m1168/audit.txt) checks three auxiliary lemmas only. Reuse a surviving branch to identify the scalar before taking weak operator closures. Strong operator compactness alone fails by the rank-one example.

### Chapter 46 Q14–15

[Pure discrete spectrum and remaining source checks](ReturnTests/Pisot.md).

## Separated observations — Chapter 32

- [m614, m622, m623: complete answers and scope boundaries](SeparatedObservations/README.md). The m614 chart does not establish the converse in m607 (the published product result has its own range restrictions); the other two answers share the marked-point estimate. No m607, m605, m613 closure recorded by this pass.

## Polish-domain recovery: uncounted extensions

- m351 (Ch. 15 Problem 7): the converse is exactly Reznichenko (2008), DOI 10.1016/j.topol.2007.04.030. Publisher abstract confirms the conclusion; no independent reconstruction here. m349 is now answered by [explicit escaping cylinders](../solved/m349/README.md); m350 still needs WAP, not mere stratifiability or M1. See [scope notes](PolishRecovery/README.md#scope).
- m616/m617: the marked-point metric inverse does not intrinsically identify singleton or marked subspaces under arbitrary homeomorphisms of distinct hyperspaces; no third closure from m622/m623.

## Relative-deformation invariant, remaining obligations

- m621 and m802 are now complete written [solutions](InvariantRelative/Proofs.md) with local Lean replay. m559 and m560 require a realization or exclusion theorem for positive terminal displacement; m714 requires exclusion of every contraction (not only a contraction fixing its Q-point); m715 requires compatible global contractions on each subcontinuum. m713 and m737–m739 are newly annotated conditional transfers, not solutions. [Audit and screening notes](InvariantRelative/README.md).

## Cantor orbit witness: transfer boundaries

[Common proof and candidate boundaries](CantorOrbits/README.md): m699 and m701 complete; m700 independent Li–Ye transfer. No extra third application of this witness established. m748/m749 still need open maps rather than merely closed quotient maps; m746 remaining fan clauses and m715 selection step unresolved in this pass.

## Arc lifting and fibre separation: transfer boundaries

[Proof and screening notes](ArcLifting/README.md). m693/m694 and m697 have complete written answers. m695/m698 require Wright's corrected monotone-preimage criterion; m696 semi-confluence does not imply the pointed arc-confluence hypothesis; m748/m749 demand open images, not sections. m690/m706 published L0 criterion not independently reconstructed. No further arc-lifting closure.

## Finite branch-skeleton recovery

[Common proof](BranchSkeleton/README.md): m704/m705 complete as a credited reconstruction of the finite direction plus published infinite-direction theorem. m703 still needs uniform approximation of each given monotone map rather than a homeomorphism of the two spaces; no full classification inferred. m702/m706/m695/m698 require different arguments.

## m703 — Near-homeomorphisms for finite branch sets

[Written proof](MarkedBlocks/README.md#m703-partial--all-dendrites-with-finitely-many-ramification-points), reusing the finite skeleton from m704/m705: match the finitely many large target arms, biject the remaining small arms, and interpolate the monotone restrictions into strict interval homeomorphisms. Includes infinite valences. Full classification (infinite branch sets) remains unresolved here. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49336672419) checks the interpolation and compatible-coordinate kernels, not the whole topology.

## Arc-dense skeleton matching: m703 and m702

[Section 7](ArcDenseSkeleton/README.md#7-m703-a-further-partial-result-for-dense-branch-sets) proves the finite-mark approximation equivalence for a monotone surjection of a dendrite with dense branch points. It does not construct those automorphisms for arbitrary f. Finite-branch case remains in MarkedBlocks. m702 dense-branch subclass follows from the known Ważewski classification and finite-mark extension theorem; nondense branch set requires further classification. m691/m692 are complete separate structural answers.

## Stationary and cofinal recovery — m634, m636, m637, m702, m703

[Manuscript](PrefixRecovery/README.md). m634 requires (K) for all permutation maps. m636: exact connectedness and dimension <=1 for two continuous interval maps. m637: common forward/inverse modulus controls permit approximate conjugacy recovery; effective modulus selection not supplied; skew tent example obstructs piecewise differentiability. m702: necessary nondense-branch restrictions, not within-class transitivity; m703: general approximating automorphisms still missing. None counted by this round.

## Symmetric stage recovery (m603–m605, m616, m618)

[Written manuscript](SymmetricStageRecovery/README.md). m605 is complete and recorded separately. m603 and m604: tree-like candidates excluded, but the printed hypotheses do not ensure tree-likeness. m616: canonical arc correspondence is continuous iff the dendroid is a dendrite; arbitrary homeomorphisms remain unclassified here. m618: finite-to-one quotient avoidance transfer proved, product avoidance hypothesis not established. Published affirmative answer credited, not promoted. [Audit 49370138247](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49370138247) verifies three local Lean declarations and an independent detector replay; not the full topology.

## Closed-set avoidance through light quotients

[m618](../solved/m618/README.md) is now complete: small disjoint compact obstacles cannot block a product crossing with a larger transverse continuum. [Full proof](CrossingAvoidance/README.md) gives zero-dimensional closed-set aposyndesis in products and their light quotient images. This completes the missing product hypothesis in the earlier SymmetricStageRecovery manuscript. m600 still asks for all n≥3, not merely n=3; m603/604 require new unicoherence obstructions; m616 needs arbitrary homeomorphism recovery; m617/619 and m601/602 require different witnesses. No further closures counted. [Local Lean audit 49373334361](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49373334361).

## Normalized finite-set charts and Whitney-level transport

[m582](../solved/m582/README.md) and [m606](../solved/m606/README.md) are complete written answers with [shared local audit 49378433891](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49378433891). The [manuscript](NormalizedCharts/README.md) also proves the finite-graph case of m607, not the general cell-to-od implication, and the inclusion-preserving case of m616, not the arbitrary-homeomorphism case. m580 excludes arcs, m581 and m583 require recognition beyond the interval example. m615 concerns decreasing Whitney levels; lifting paths and triods does not suffice to transport arbitrary subcontinua or hereditary arcwise connectedness. m509 has a published negative-answer lead (Illanes, 2023), not reconstructed here. No further count. The two closed results have distinct decisive mechanisms, not a shared one-slot family.

## Radial shape recovery and finite extremal witnesses

[m583](../solved/m583/README.md) is a complete credited deduction, extending the constructive scalar/shape mechanism of m582. The reverse cone recognition theorem is a published input, not proved independently. [Manuscript](RadialRecovery/README.md) records partial m572 (arcwise-connected case), m573 (finite extremal witness criterion, not an existence classification), m574 (suspension preservation under an additional hypothesis), and transfer obstacles in m576, m577, m581, m584, m607, m611, m615, m616. No third exact closure in this family. [Local audit 49382598450](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49382598450).

## Local germ recovery: product versus cone

[m581](../solved/m581/README.md) is answered affirmatively in the [written manuscript](LocalGermRecovery/README.md). The proof derives finite polyhedral factors and excludes branch singletons by the multiplicative regular-component profile. An alternative local-homology obstruction for m583 is also preserved, but m583 was already recorded by another branch at 682b2c077e005801bb32a7b1232385433ea92cf6 and is not counted again. The same marked germ does not automatically solve m577–580, m584, m607, m611–612, m615–617, m619, m702–703 or m759–762. [Audit 49384792260](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49384792260) covers four local arithmetic declarations and one independent detector replay, not the full topology.

## Primitive circular coordinate and cyclic cover recovery

[m603](../solved/m603/README.md) and [m604](../solved/m604/README.md) now have complete written common-witness answers in [CyclicCoverRecovery](CyclicCoverRecovery/README.md), replacing the earlier partial obstruction. The resulting indecomposable hereditarily unicoherent continuum has a monotone quotient from F_2 onto the circle. [Corrected local audit 49393730913](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49393730913) passed; global topology written, independent external review invited. No third new marginal claimed. m605 was already recorded. m545–546 require absolute retracts, m590–600 fixed-point hypotheses, m654–656 homogeneity, m588 a mean; no transfer claimed. No duplicate counts.

## Approximate folds, light pullbacks and monotone quotient obstruction

[m512](../solved/m512/README.md) and [m513](../solved/m513/README.md) use the same interval lifting theorem and summable separation margins. The metric version is affirmative, the unqualified nonmetric version false by Smith. [m664](../solved/m664/README.md) reconstructs the published Illanes counterexample using synchronized light pullbacks. [m649](../solved/m649/README.md) is a third application of the m603–604 monotone-circle obstruction, together with the published classification already recorded at m657. [Manuscript](FoldAndLightRecovery/README.md); [audit 49396517289](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49396517289) passed for three local declarations, 6667 finite fold tests and independent detector replay; global proofs written, not fully formalized. m514 remains pending: the approximation argument in dimension 2 is not justified by planarity alone. No duplicates or claimed priority.

## Convergence capture: Chapter 39

- m826: [exact finite-target classification](https://github.com/luiscnoguera/Topology-Open-Problems/blob/3535b4acd9cc38fa41d27c321ae9be9b5356c4cf/research/CutCapture/FINITE-TARGETS.md) (finite target T0 iff all omega-surjections are triquotient), [unbounded-chain obstruction](https://github.com/luiscnoguera/Topology-Open-Problems/blob/3535b4acd9cc38fa41d27c321ae9be9b5356c4cf/research/CutCapture/README.md); unrestricted classification remains open.
- m827: [negative answer in ZFC](../solved/m827/README.md); supersedes the earlier sufficient condition.
- m829: [negative answer with audited recovery kernel](../solved/m829/README.md); supersedes the earlier unpromoted manuscript.

### Further Chapter 39 transfers

- m821 and m831 have now been answered; see the [finite factor obstruction](../solved/m821/README.md) and [Stone descent criterion](../solved/m831/README.md). m826, m830 and m832–m834 remain pending; no new claim for them.

## Two-edge round

- m834 now has a [written full criterion and audited kernel](../solved/m834/README.md).
- [m832 written relative criterion](TwoEdgeRecovery/APP-EXPONENTIATION.md): dedicated audit outstanding; not counted.
- [m826, m830, m833 remaining notes](TwoEdgeRecovery/REMAINING.md): no unrestricted closure.

## Finite coefficient and ordinal cut recovery

- m1234: [integrated dense hereditary result](../solved/m1234/README.md).
- m1224: [local finite-point readers and products](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c722b9c1bd39317735752a2bae496fb45f4718eb/research/FiniteCoefficientRecovery/LOCAL-READERS.md), sufficient class only.
- m1201/m1202: [integrated with sequential-space audit](../solved/derived/SequentialLayerRecovery/README.md), under explicit intrinsic-linear interpretation. m1200 remains pending.
- m1216, m1218, m1219, m1226, m1227, m1233, m1235: now [integrated with a scoped local audit](../solved/derived/OrdinalCutRecovery/README.md).

- m1228/m1229: [ordered-product extension](https://github.com/luiscnoguera/Topology-Open-Problems/blob/5eb3d7c7c831205ced67fb0d1e5279d14154bfba/research/FiniteCoefficientRecovery/ORDERED-PRODUCTS.md) proves countable metacompactness of Cp of arbitrary products of compact LOTS, bounded-layer equivalence for those products, and two-point linear extension for closed subsets of compact LOTS. General problems remain open here.

## Open germ round

- [m830](../solved/m830/README.md), [m832](../solved/m832/README.md) and [m833](../solved/m833/README.md) recorded with written proofs and audited kernels.
- [m826](OpenGermRecovery/M826-ALEXANDROV.md): exact classification when both spaces are Alexandrov (arbitrary branching), but arbitrary source remains unresolved.

- m1229/m1203/m1204: [closed-image recovery](https://github.com/luiscnoguera/Topology-Open-Problems/blob/9d280620b1cbca2bbe8fc75427c8e4b7c3719b51/research/FiniteCoefficientRecovery/CLOSED-IMAGE-RECOVERY.md), written partial results and exact bounded-layer reduction. m1225/m1232: [new written dyadic sensitivity candidates](https://github.com/luiscnoguera/Topology-Open-Problems/blob/2df8461974fcb954308039deaf30c9b408e74540/research/FiniteCoefficientRecovery/DYADIC-SENSITIVITY.md), not counted pending dedicated audit and scope review.

## Dyadic sensitivity: updated status

m1225, m1228, m1232 are now [integrated with scoped audit](../solved/derived/DyadicSensitivity/README.md); earlier candidate and restricted closed-subspace notes are superseded for these marginals. m1224, m1229 and the general product questions remain pending. The counterexample for m1228 uses the published 1997 negative compact theorem.

## Chapter 39 closure

[m826](../solved/m826/README.md) now has an unrestricted target-only characterization using a single canonical forest and a set-sized fixed-point test. This supersedes the earlier restricted Alexandrov and finite-target classification notes as the main answer; they remain historical special cases. m821–m834 are all recorded. No claim of complete literature priority or end-to-end formalization.

## Chapter 55 remaining scope

m1229 is now [resolved](../solved/m1229/README.md), superseding earlier restricted bounded-layer notes. [Weighted iteration and interior recovery](https://github.com/luiscnoguera/Topology-Open-Problems/blob/0fec2069284525e8a7e10d76d971defee2df19fe/research/FiniteCoefficientRecovery/ITERATION-AND-ADDITIVITY.md) gives closed labelled finite-power embeddings into double Cp and the Baire-domain closed-additivity reduction, not answers to the eight remaining questions.

## Stone edge round

[m1498](../solved/m1498/README.md) recorded as an intrinsic characterization, not a universal coatomistic theorem. [m1499 finite height](StoneEdgeComposition/FINITE-HEIGHT.md) and [m1502 complement counts](StoneEdgeComposition/EQUIVALENCE-COMPLEMENTS.md) remain partial; [m813](StoneEdgeComposition/GROUP-FAMILY.md) is a written negative candidate awaiting separate audit. Six Chapter 64 marginals remain.

## Chromatic obstruction round

[m1499](../solved/m1499/README.md) and [m1500](../solved/m1500/README.md) now have complete written negative answers with audited kernels. They supersede the finite-height-only statement for m1499 and the earlier m1498 universal open-status note. m1496, m1497, m1501, m1502 remain uncounted; the m813 group manuscript is unchanged.

## Anti-atom scale round

[m1497](../solved/m1497/README.md) now has a complete written ZFC answer with audited kernel. [m1496 maximum count](AntiAtomScale/MAXIMUM-COUNT.md) and [first-difference factor](AntiAtomScale/LABEL-FACTOR.md) give the maximum for one free ultrafilter and a sufficient criterion for arbitrary countable free ultrafilters, not a general count. [m1502 principal anti-atom complements](AntiAtomScale/PRINCIPAL-ANTIATOM-COMPLEMENTS.md) gives an exact additional class, not the entire spectrum. m1496, m1501 and m1502 remain uncounted.

## Ramsey type and complement count round

[Three remaining Chapter 64 marginals](RamseyComplement/README.md): m1496 exact finite Fubini power counts, finite-degree reduction and arbitrary-cardinal maximum examples; m1501 sufficient matching selection criterion; m1502 complete principal classification and maximal counts under the matching criterion. These are partial relative to the original unrestricted questions. All three remain uncounted. Eleven Lean kernel declarations and four finite ternary tables verified in [combined audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49428731085); full proofs written.

- Chapter 56 m1301/m1310 now recorded with written proofs and scoped audit; m1305 external only. m1299 recent Ishiki preprint remains uncounted pending review. See [shared note](../solved/derived/HyperspaceDimension/README.md).

## Chapter 64 — Rectangular classification round

[ComplementGlobal](ComplementGlobal/README.md) records exact rectangular existence, principal selection and complement counts, all anti-atom complement counts using published classification, one/two indiscrete block extensions, and RK lower bounds with exact selective minimum. Weighted selection assumes sup-separability of the bounded one-sided function space, not merely a countable base or countable support. [Audit](ComplementGlobal/AUDIT.md) covers eleven elementary declarations only. m1496, m1501 and m1502 remain uncounted.

## Chapter 64 — Obstruction round

[ComplementObstructions](ComplementObstructions/README.md): exact count in no-selective-predecessor regime on countable sets, conditional finite Laflamme values, finite-degree transitivity obstruction, two total-boundedness reductions, counterexample to arbitrary principal coarsening, and complete kernel-cut classification. The independence statement concerns the universal maximum assertion, not the full m1496 question. Q6 is not refuted by the coarsening example. Q7 unrestricted spectrum remains open. Ten elementary Lean declarations audited; global proofs written. No additional marginal counted.

## Chapter 64 — Anchor and profile round

[ComplementRefutation](ComplementRefutation/README.md) records the four non-isolated point theorem, countable and arbitrary-cardinal locally finite regimes, partition semilattice bounds, and discrete-summand reflection. No counterexample to unrestricted m1501 found; neither unrestricted count question is decided. Eight elementary declarations pass Lean; reflection is written only. No increment to the resolution ledger.

## Chapter 64 — Four-point threshold and block-filter classification

[FourPointThreshold](FourPointThreshold/README.md): exact count for separated metrizable uniformities and all infinite separated totally bounded uniformities; extension to doubly point-symmetric Hausdorff quasi-uniformities with finite-cover separation; complete classification for fixed disjoint block filters. These are partial relative to unrestricted m1501/m1502. m1496 unchanged. No ledger increment. [Audit scope](FourPointThreshold/AUDIT.md).

- Chapter 58 m1345/m1348/m1350/m1367/m1368 registered with written proofs and audit 49440355226. m1349 pending separate finite-support audit. Borst's 2023 conference abstract asserts non-3-C and a strongly infinite-dimensional square, but the underlying complete proof was not verified; related m1341/m1343/m1344/m1357/m1364/m1369 stay uncounted on this basis.

## Chapter 64 — Proximity rigidity

[ProximityRigidity](ProximityRigidity/README.md): single symmetric proximity class principal rigidity; exact finite-active/finite-colour complement counts; finite total active proximity selection on countable sets without finite colouring; minimum anti-atom count on arbitrary supports; exact larger-normal-measure product count; maximum count from infinite partition chains modulo a countable ultrafilter. All are partial relative to m1496, m1501, m1502. Five elementary Lean declarations verified; global proofs written. No new marginal counted.

- m1349 is now registered after successful audit 49440815560; replaces its earlier pending status.

- Chapter 58 m1371–m1374 registered after audit 49442485341; external theorem explicitly credited. Nonweak covering-rank equality m1364 and product formula m1370 remain unproved.

- m1359 and m1361 registered after audit 49444659902. m1362 negative for metrizable compacta by Levin, general nonmetrizable question unresolved.

- m1360/m1363 registered after audit 49445957305; full written counterexample with TBE and classical inputs credited. m1362 remains partial.

- Chapter 60: [m1428](../solved/m1428/README.md) closed with weight distinction; m1422/m1423 only for multiplicative functors. [Additional metric transfers](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1407bc260344446e14e4ba665e824cfb2727d2c6/research/MetricExtensionRecovery/FREE-EXTENSION-OBSTRUCTION.md): two/three-anchor comparison, finite discrete free-group construction, and rederivation of existing P1008/P1010 results; m1400/m1402 remain pending overall. Audits 49448829841 and 49450225742.

- Chapter 60 m1422 and m1423 registered after audit 49452094993. m1429: [positive restricted spectral theorem](https://github.com/luiscnoguera/Topology-Open-Problems/blob/4a474657fe9840c9fe054c2f1d1eb0e859009827/research/MetricExtensionRecovery/FINITE-DIAGRAM-SPECTRAL-RECOVERY.md) for bicommutative generalized normal functors in regular continuous objectwise-surjective chains; the unrestricted case remains pending. No Lean audit of the entire spectral argument.

- m1429 now has a full-category affirmative spectral counterpart under the standard continuous surjective spectral hypotheses; see [written proof](../solved/m1429/README.md), audit 49455942066. Supersedes the earlier bicommutative restriction. m1425/m1426: [one ordinary normal zero-dimensional source for all finite-degree targets](https://github.com/luiscnoguera/Topology-Open-Problems/blob/40a47cb96e398e9d4b3f9dec1ce1820d2f323ce5/research/MetricExtensionRecovery/ZERO-DIMENSIONAL-COUNIVERSAL.md); infinite-degree case open here. [Endomorphism probe](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ea3dc3503bb45fb429d0192d6f73365c696d4ec4/research/MetricExtensionRecovery/ENDOMORPHISM-PROBE.md) bounds the generalized couniversal weight by the continuum, not the weight-preserving normal version.

- m1433–m1435 registered after audit 49457326474. m1440: the planar rational-curve example of Daghar–Naghmouchi (2022), Example 4.9, is not taken as resolving BST 7 without a verified local arc-connectedness argument. BST 5–8 remain pending.


### m1402 — exact finite separation of Lipschitz extension constants (2026-12-15)

- [Audited counterexample](LipschitzCutCompatibility/README.md): four-point S and ten-point X with the total-variation metric have scalar extension constant 1 and pseudometric extension constant 15/14. This refutes the universal equality conjecture of Repovš–Zarichnyi (2012); symmetry averaging, seven cut generators and an exact dual certificate provide the matching bounds. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49473760653), commit `79ce09885c00bfc2990d95bd64cb6e588847e70c`.
- [Written finite-domain comparison](LipschitzCutCompatibility/FINITE-DOMAIN-COMPARISON.md): lambda(S,X) <= 2 Lambda(S,X) for finite S (arbitrary metric X), by cancellation of a common reference term and a mass-zero projection. The unrestricted comparison remains pending, so m1402 is not counted.
- [Dimension follow-up](LipschitzCutCompatibility/DIMENSION-FOLLOWUP.md): source-dependent m1369 transfer and partial m1392/m1393 results; no additional closure.


## Chapter 40 — rank recovery and character tests

m864/m865 registered as sufficient-condition answers after audit 49476702709. m866/m867 have an exact bounded compact abelian classification, not the unrestricted one. [Written evaluation and cocyclic quotient criteria](BoundedExponentRankRecovery/CHARACTER-EVALUATION.md) for m846/m847/m849/m851/m868 await scope and audit review; m848/m852 remain open in this round. m850 is already answered in the book's Discussion 3.3(a), not counted here.


## Chapter 40 — audited character criteria

m846/m847/m849/m851/m868 registered after audit 49477903540; m850 external/book-only. m848 remains pending (no nontrivial general countable compactness criterion certified here); m852 remains pending (countably infinite G and countable A,B give the rational-space homeomorphism case only). The earlier character-evaluation note is superseded by the [shared manuscript](../solved/derived/CharacterAnnihilatorRecovery/README.md).


## Chapter 69 — selective time reversal and ends

[Written research manuscript](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f804dd310a831f853b4d8a04e0ff2e41ea57bde6/research/DynamicalProductRecovery/README.md): m1594 sufficient-condition candidate for product saddles; m1596 fixed Conley index with arbitrarily many Freudenthal components, partial. Neither counted by this commit. m1477 first-clause cardinal argument already present in its earlier solution note; no duplicate result.


### Chapter 69 follow-up: m1594 registered, m1596 partial

[Shared written proof](../solved/derived/DynamicalProductRecovery/README.md): the common compact trapping block and signed commuting flows give m1594 without global product or local compactness assumptions on the ambient ANR. Audit 49484100951 passed on the earlier three algebraic product/reversal declarations. For m1596, the quotient by the zero-dimensional end space preserves Čech cohomology above degree one, and the pair exact sequence calculates the lost low-degree data; no general dynamical theory yet. m1595 remains pending.


### m1596 — compact outgoing section and marked end recovery (2026-12-15)

[Conditional collar theorem](DynamicalProductRecovery/END-COLLAR.md). A compact outgoing transversal determines the Freudenthal remainder as its component quotient and its incidence with core components. The general unstable space need not have the required collar; no marginal closure or formal audit is claimed.

### m966 — alternative proof registered after audit

[Equivariant tail recovery](EquivariantTailRecovery/README.md): a quartic disjoint-support test and an invariant observer distinguish weak-null sequences in the real ℓ⁴ sphere. Earlier negative answers exist. Superseded by the [registered project answer](../solved/m966/README.md) and [successful scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358). m972 was reclassified as a credited transfer to all stated exponents. No additional count for the earlier direct external answers.


### Equivariant free-group recovery (2026-12-15)

[m979](../solved/m979/README.md) registered after [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49580673413). [Shared manuscript](EquivariantProfileRecovery/README.md) also records the restricted cardinal construction for m974 and a proof of algebraic freeness for trivialized free actions X=G×Y (m980). Neither partial marginal is counted.

### Two-letter metric transfer, 2026-12-15

[Shared manuscript](EquivariantProfileRecovery/PAIR-TRANSFER.md): m1545 and m1546 registered as complete written answers with [scoped metric/algebraic audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49583756998). The action criterion for the free abelian and free SIN groups is exact in those categories; for the ordinary nonabelian Markov group it gives necessity only. No additional marginal, in particular no general m980 closure.

### m1532 and m980 — signed pairs and equivalence quotients (2026-12-15)

[Shared written theorem](EquivariantProfileRecovery/SIGNED-PAIR-DIMENSION.md): the ordinary Graev metric completion is zero-dimensional precisely for a uniformly discrete pointed generating metric, in both free and free abelian cases. This answers the specific completion clause of m1532, not the general unequal-dimensions question. For m980, finite-letter equivalence quotients separate every nontrivial reduced word under a compatible non-Archimedean locally controlled action; arbitrary automorphic actions remain pending. m1544 is a separate [complete counted answer](../solved/m1544/README.md). [Four scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49586141726).

### m1559 — canonical retractions for a countable space with one nonisolated point (2026-12-15)

[Section 7 of the Mal'tsev parity manuscript](EquivariantProfileRecovery/MALTSEV-PARITY.md#7-m1559--the-one-nonisolated-point-clause-partial-marginal) proves r-infinity-retrality, hence every odd finite r_n-retrality, without assuming first countability. The other clauses of m1559 remain pending. The five separate complete questions m1552, m1555, m1556, m1557 and m1558 are counted; m1553 and m1554 remain pending. [Shared scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880).

### Elementary difference rule expansion (2026-12-15)

[Proofs](EquivariantProfileRecovery/DIFFERENCE-RULES.md) · [Possibility tree](EquivariantProfileRecovery/POSSIBILITY-TREE.md). m980 has a new sufficient condition via continuous equivariant locally convex linearizations; it is not proved for arbitrary automorphic actions. m1562 has an exact written configuration criterion and is registered as a complete answer. m1568–m1569 have explicit pair-saturation tests, not general existence/classification. m1553: M-infinity-retrality equals retrality. m1559: coarser non-Archimedean topology with the stated closed-base condition transfers the all-length result. The [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49592476683) only checks algebraic kernels.

### Split difference recovery (2026-12-15)

[Written proofs](EquivariantProfileRecovery/SPLIT-RECOVERY.md) · [updated tree](EquivariantProfileRecovery/POSSIBILITY-TREE.md). The general m980 problem is equivalent to Hausdorff faithful split centralizer amalgamation; compact witnesses and k-omega witnesses with k-omega acting groups are affirmative. The general m974 compact universal problem remains pending; locally compact acting groups now have a proof at all eligible cardinal weights, and all omega-narrow groups admit universal Stone compacta. The total-variation obstruction is sharp for the smoothing approach. m1569 has the trivial-action Magill reconstruction. m1560 retains the unresolved manifold clause despite a direct external compact metrizable counterexample. [Scoped kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49600363565); no new count.


**Compact word-stratum transfer:** [SPLIT-RECOVERY.md](EquivariantProfileRecovery/SPLIT-RECOVERY.md#8-compactification-and-finite-word-strata-remove-the-k-omega-witness-hypothesis-in-m980) proves m980 for locally compact or k-omega acting groups alone, using equivariant compactification and Graev's compact strata. General case remains pending. Previous [audit 49600363565](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49600363565) completed successfully; the new topological argument is written, not formally audited.

### Local Lie detection and precompact recurrence (2026-12-15)

[Proofs](EquivariantProfileRecovery/LOCAL-LIE-RECOVERY.md) · [tree](EquivariantProfileRecovery/POSSIBILITY-TREE.md). m980 is proved for all locally compact automorphic witnesses and arbitrary acting G by finite coset Lie detection and coinduction. General m980 pending. m1561: if m(b,a,b)=b for distinct points then the specified canonical r^m and R^m fail continuity in the precompact free topology; examples are the two-point compactum and the interval with clamped ternary subtraction. The general retract existence clause remains pending. Neither marginal counted. Audit [49612965597](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49612965597) at 0ee8144cc9a9e1ac1a530345ff0a44f41fdf5d4e: successful: four scoped declarations use only propext (logs checked); the complete topological arguments remain written.

### Spherical pair selection (2026-12-15)

m1560 now has a [complete registered sphere counterexample](../solved/m1560/README.md) with [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49614866615); it is not a partial marginal. The previous local Lie audit [49612965597](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49612965597) passed four declarations; m980 and the existential clause of m1561 remain pending. m969 is a separate external answer.

### Canonical actions and completion cores (2026-12-15)

[Proofs](EquivariantProfileRecovery/CANONICAL-ACTION.md). m1570 has a [registered exact characterization](../solved/m1570/README.md). m1568 has a necessary-and-sufficient criterion for precompact acting groups using the orbit-completed core in any proper compactification. m1569 has a sufficient equal-core condition; general abstract semilattice isomorphisms remain pending. m974 and m980 transfer to acting groups with locally compact completion. For m1561, Cauty's counterexamples exclude uniformly continuous retractions and pseudocompact witnesses but not arbitrary precompact witnesses. [Five scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49617573363); only m1570 counted.

### Third adaptive round

[Report](ProofToolsCommon/ROUND-3.md). m1236: cancel any totally path-disconnected factor using a closed dimension-preserving countable-arc extension. m746: three dendroid classes negative by hereditary transfer, fan classes pending. m233/m236 small-cardinal cases; m215 non-Menger finite-power obstruction; m748/m749 local-connectivity gate; m20 locally Lindelöf; m630 restricted critical-orbit obstruction. m844 and m848 are complete written deductions registered separately, not partial. No new audit.

### Fourth adaptive Proof Tools round

[Written report](ProofToolsCommon/ROUND-4.md): algebraic necessary conditions in m841, recent provisional preprints for m842–m843, monotone-tail criterion m631, finite branch obstruction m706, confluent finite-fiber obstruction m707, Helly intersection for m711–m712, quotient-homotopy gate m713, and finite-group ultrafilter graph witness for a subclass of m853. None of these is counted. m854 is registered as a sufficient-condition answer and m742 as a direct published answer. No new Lean audit.

### Fifth adaptive Proof Tools round

[Report](ProofToolsCommon/ROUND-5.md): m866 classified within the countable metrizable residually-p and residually-q class; m8 positive for compact zero-dimensional metrizable domains over arbitrary infinite homogeneous LOTS. m870, m720, m738–m739 and m775 receive restricted obstructions or scope checks. None of these seven is counted. m855–m857 registered as written sufficient-condition answers; no new Lean audit.

### Sixth adaptive Proof Tools round

[Report](ProofToolsCommon/ROUND-6.md): finite-fibre dimension inequality m1543, norm-Baire reduction m1222–m1223, compact-lifting test m859–m860, null-wedge means m729, restricted m728, m730 and m1230. These nine marginals remain pending. m858 alone is counted as a complete credited deduction. Finite regression, no new Lean audit.

### Seventh adaptive Proof Tools round

[Report](ProofToolsCommon/ROUND-7.md): finite GH distance-table strata, explicit failure of global permutation formula, closed convex GH class and sigma-compact polyhedron subclass, Hilbert additive-group division algebra obstruction, Wijsman ANR classification for discrete and compact carriers, finite-branch near-homeomorphism theorem, completion transfer of dimension coincidence, and Baire obstruction to strongly countable-dimensional infinite-dimensional homogeneous compacta. m1299 is provisional. m702 is external-only; no new project closure or Lean audit.

### Eighth adaptive Proof Tools round

[Report](ProofToolsCommon/ROUND-8.md): exact finite-tree subclass of m695; continuous family of minimal ample witnesses and diameter obstruction m803–m805; consistent negative m216–m217 under b=d, not unconditional; m238 small-cardinal result and prior bounds for m232/m237. m115, m119, m801, m1158 remain open here. Only m688, m690 and m698 are counted; latter two external. No new Lean audit.

### Ninth adaptive Proof Tools round

[Report](ProofToolsCommon/ROUND-9.md): exact representation-realization criteria m835–m838, negative clauses m743–m744, return-time gate m1062, full-support implication m1064/m1065, comparison-only obstruction m372. m68 external candidate unverified. Only m839 registered as a credited exact algebraic criterion; no new Lean audit.

### Round 10 — obligation-first checkpoint

[Report](ProofToolsCommon/ROUND-10.md) and [obligations](ProofToolsCommon/ROUTE-OBLIGATIONS.tsv). m377–m378/m380, m120/m123–m125 and m1607/m1609 remain pending. Fixed-height forcing does not give simultaneous consistency; the isolated-point cardinal bound rules out one tall-space shortcut under GCH. m835–m838 unchanged. m379/m840 direct external closures only.

### Eleventh incremental Proof Tools round

[Report](ProofToolsCommon/ROUND-11.md): m288 union theorem for kappa<h and the Laver-model case; remaining obligation h≤kappa<b. m611 and m612 require intrinsic singleton recovery; m617 requires full action rather than singleton preservation. m290 has no closure. m609 and m289 are direct external closures. No new Lean audit.
