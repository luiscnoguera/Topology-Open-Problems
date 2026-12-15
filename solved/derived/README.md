# Verified derived theorems

[P70: sufficient conditions for real-harmonicity, real-consonance and real-concordance](../P72-P73/README.md#related-sufficient-conditions-p70). The compact-parameter core is verified in Lean, with no claim of a necessary-and-sufficient characterization or a separate numbered resolution.

## Current certified status — 2026-12-10

P1011 has mathematical answers to all four lettered subquestions; this is ONE numbered problem, not four. Formal completeness differs by part. No claim of independent review.

| Result | Mathematical answer and formal boundary | Exact evidence |
|---|---|---|
| P1011(a) | Negative, verified matrix-unit cube counterexample | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/README.md), [commit e3f4a96](https://github.com/luiscnoguera/Topology-Open-Problems/commit/e3f4a9600574caefa01f43a79d4727160773566e), [CI 48490684882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882) |
| P1011(b) | Affirmative in general, integrated Lean theorem `InverseFiber.P1011b_general`; compact Hausdorff inverse semigroup with second-countable idempotents, no Lawson or maximal-group metrizability | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011b.md), [commit f0c7d49](https://github.com/luiscnoguera/Topology-Open-Problems/commit/f0c7d4954ae971abf0470d85768a95355d7dd907), [CI 48607032133](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48607032133) |
| P1011(c), ordinary and hereditary | Negative, verified matrix-unit and split-cut jump-group counterexamples respectively | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/README.md), [commit e3f4a96](https://github.com/luiscnoguera/Topology-Open-Problems/commit/e3f4a9600574caefa01f43a79d4727160773566e), [CI 48490684882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882); [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011c-hereditary.md), [commit 60dc1e5](https://github.com/luiscnoguera/Topology-Open-Problems/commit/60dc1e56f98487046d3fb245545c54076b086536), [CI 48595673240](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48595673240) |
| P1011(d) | Negative for all six classes in writing; compact inverse structure, fragmentation/RN and Corson obstructions checked, Eberlein/Gul'ko/Rosenthal class bridges remain written | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011d.md), [commit ea05867](https://github.com/luiscnoguera/Topology-Open-Problems/commit/ea05867aba696884dc10830ff584697fd3f2a652), [CI 48587755082](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48587755082) |
| P62–P63 | Two numbered questions, exact classification for unrestricted domains: target contains a Sierpinski subspace iff it detects consonance universally. Lean `FunctionCertificates.universal_detector_characterization` assumes one nonconsonant domain; nonconsonance of Q is a published input (book p.19), not proved in Lean. Not a third solved problem and not full P76. | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P62-P63/README.md), [commit c7d1cbe](https://github.com/luiscnoguera/Topology-Open-Problems/commit/c7d1cbe2246821c646c660085c209f58735f596d), [CI 48608685669](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48608685669) |
| P28 | Family complete: nonempty real well-orders and duals, except 2 and omega/omega-star; singleton by empty tree only. Not general P28. | [Proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/derived/RelationalCertificates/P28WellOrders.md), [commit af3844c](https://github.com/luiscnoguera/Topology-Open-Problems/commit/af3844ce56f0712bfa799fd89548ab9e3feb834b), [CI 48615372454](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48615372454) |

P1011(b) proof uses conjugation transport and finite-arity meet/Haar capacity; only standard axioms. Banakh 2003 full text remains unavailable; separate 2003 Clifford-(c) claim remains unreconciled, not a formal gap in the concrete example. P28 not fully classified; P76 remains partial. All three latest CI logs independently re-read: jobs 149368716349, 149374701196, 149378119085, success and standard axioms only. Historical checkpoints below are retained for provenance and do not override this status.


These are not additional solved numbered book problems. Each directory gives the result, proof argument and formal evidence.

| Topic | Result | CI |
|---|---|---|
| [Fibering](Fibering/README.md) | Quantitative uniform-fiber bound | [48369666989](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48369666989) |
| [Union](Union/README.md) | Shared-scale bound and exact zero/mixed cases | [48372783094](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48372783094) |
| [D-space](DSpace/README.md) | Sigma-compact T1 case | [48370464854](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48370464854) |
| [Efimov](Efimov/README.md) | Exact trace reduction and countermodels | [48370464854](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48370464854) |
| [Nagata](Nagata/README.md) | Promoted to [complete P1006 reconstruction](../P1006/README.md) | [48378936663](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663) |
| [Lipschitz extension](LipExtension/README.md) | Cone-to-linear transfer on uniformly discrete bounded domains; P1010 partial | [48380067114](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380067114) |
| [Coarse rank](CoarseRank/README.md) | Exact coarse invariance of all ordinal upper bounds | [48380575181](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380575181) |
| [P1010 equality conjecture](P1010Equality/README.md) | Exact finite separation, lambda=1 and Lambda=15/14 | [48395155343](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48395155343) |
| [Omega union](Union/README.md#rank-at-most-omega-uniform-first-mesh) | Exact conditional omega bound | [48384306351](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48384306351) |
| [Ordered domains](LipExtension/README.md#ordered-domains-aspect-ratio-free-bound) | lambda <= 2 Lambda under interval-order hypothesis | [48384610342](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48384610342) |
| [Extension compactness](ExtensionCompactness/README.md) | Fixed-domain finite ambient reduction | [48389439864](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48389439864) |
| [Three terminals](ThreeTerminal/README.md) | Lambda <= lambda for three-point domains | [48394289691](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48394289691) |
| [Weighted cut basis](CutBasis/README.md) | Norm-preserving kernel-to-scalar transfer under cut-basis certificate | [48395432173](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48395432173) |
| [Higson separators](HigsonCertificates/README.md) | Separation equivalence, chain cuts and conditional zero-dimensional covering bridge | [48403277039](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48403277039) |
| [P1008 vector/bi-invariant variants](P1008Vector/README.md) | Negative answers, two independent formal proofs; left invariance remains open here | [48398928148](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48398928148), [48398723231](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48398723231) |
| [P1008 left-invariant word construction](LeftWordCost/README.md) | Algebraic extension, positive finite discrete case, precise continuity obstruction | [48402179421](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48402179421) |
| [Stretched cut basis](StretchCutBasis/README.md) | lambda <= K Lambda for a cut certificate of stretch K; finite tree corollary | [48402238124](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48402238124) |
| [P1011 countable fibers](InverseFiber/README.md) | (Hereditary) separability when the idempotent set is countable | [48407131544](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48407131544) |
| [P1012 compact closure](CompactApprox/README.md) | AC iff one-step idempotence in weak AC-spaces; exclusion criterion | [48406667631](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48406667631) |
| [P20 rectangular network](RectangularNetwork/README.md) | Sigma-compact GO-space with countable rectangular off-diagonal cover is metrizable | [48421205304](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48421205304) |
| [Relational certificate calculus](RelationalCertificates/README.md) | Saturation, composition, finite domination; dense countably compact source implies 2-starcompact | [48421914555](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48421914555) |
| [Observation topology](ObservationTopology/README.md) | Exact reconstruction of topology, continuity and compactness; limitation of existential closure | [48422870600](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48422870600) |
| [Selection matrices](SelectionMatrices/README.md) | Indexed open/clopen selection and function equivalences; closed shrinking obstruction | [48430139739](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48430139739) |

D-space and Efimov share one [verified Lean module](TopologyTransfers/TopologyTransfers.lean), avoiding duplicates. CI recursively verifies every archived Lean module. [Common framework](../../research/common-certificate-framework.md).


| [P20 convex separation](ConvexSeparation/README.md) | CCC LOTS with countable rectangular cover is metrizable | [48435022248](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48435022248) |

| [Ranked inference rules](RankedRules/README.md) | Common budget predicate reconstructs P1004 and P1012 mechanisms | [48435612030](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48435612030) |

| [Common ordered witness core](UnifiedOrderedWitnesses/README.md) | Exact compact LOTS equivalence and reconstructed P18/P19 | [48434394972](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48434394972) |
| [Bernstein fibers](BernsteinFibers/README.md) | P20 topological construction under explicit classical Bernstein hypothesis | [48436864529](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48436864529) |

P20 is now completely verified: [canonical problem archive](../P20/README.md). The conditional Bernstein-fiber module is preserved as infrastructure.

- [Disjoint finite trace allocation](DisjointTraces/README.md): verified fresh-block and trace realization; auxiliary D-space/Efimov connection. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438908171).

## Fiber observation transfer

- [Fiber observations](FiberObservation/README.md): residual Lindelöfness, dense lifts, separability and P20 reconstruction; [CI 48439793661](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48439793661).
- [Fiber kernels](FiberKernel/README.md): D-property preserved by continuous closed maps with compact fibers (in the preimage direction), plus trace allocation; [CI 48439952835](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48439952835).
- [Separating parameters](../P32/README.md): verified separable wcU LOTS case; [CI 48440205279](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48440205279). Full P32 answered by prior literature, not by this partial formalization.

- [Fixed-source orbit transfer](SourceOrbits/README.md): relative openness of the target quotient, lower-witness separability criterion for P1011(c); six new verified lemmas, [CI 48441493142](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48441493142). Historical special case; both negative (c) answers now verified.
- [Exact fiber observation calculus](FiberObservation/README.md): six additional verified laws and equivalences, [CI 48442043155](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48442043155).

- [Compact approximation under maps](CompactApprox/README.md): WAC invariant under regular Hausdorff perfect surjections, AC invariant under finite-fiber perfect surjections, exact saturated Step transport; sixteen added verified theorems, CI [48444050145](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48444050145), [48444563689](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48444563689).
- [Compact Lawson models](SourceOrbits/README.md): seven new verified theorems deriving lower witnesses and orbit separability from a compact second-countable meet-compatible Lawson model, CI [48444425452](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48444425452). P1011(c) special case, not general resolution.

- [Open perfect AC counterexample](CompactApprox/README.md#sharp-failure-of-ac-lifting-even-for-open-perfect-maps-verified): explicit sequential fan × compact convergent sequence is WAC but not AC; projection is open perfect onto AC space, ten new verified lemmas, CI [48445105802](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48445105802).

- [Concrete idempotents](SourceOrbits/README.md): actual compact second-countable Lawson idempotent semilattice case, CI 48445401606.
- [Minimal rectangles](RelationalCertificates/README.md): five verified results for P22 (published Gruenhage mechanism); CI 48446470147.

- [Feeble compactness and countable clopen components](RelationalCertificates/README.md): five + six new audited theorems for P22, P34, P35; CI 48448053441.

- [Constraint compression and local finite refinement](RelationalCertificates/README.md): exact finite-intersection compactness equivalence, fiber realization, and P22 locally finite refinement, eight new audits, CI 48449352359.

- [Cone pruning and compact fiber intersection law](RelationalCertificates/README.md): six verified audits, CI 48450199318; [P31 affirmative implication](../P31/README.md) and exact compact-fiber characterization via finite intersections.

- [Chain compression, category traces and star depth](RelationalCertificates/README.md): twelve audited theorems, including P30 reconstruction, open/closed weak-perfection inheritance, and feeble compactness implying 3-starcompactness. [CI 48452236510](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48452236510).

- [Hereditary and monotone covering compression](RelationalCertificates/MonotoneCovering.md): eleven new audited structural statements for P10–P14, [CI 48453759493](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453759493).

- [Point-countable and disjoint category gluing](RelationalCertificates/README.md): seven verified statements for P21/P26, CI 48455734348 and 48456346834.
- [D-kernel closed-map transport](FiberKernel/README.md): five new verified statements, D perfect-surjection equivalence for T1 domain and closed-image preservation without compact fibers, CI 48455994841.

- [Star kernels and extent](FiberKernel/README.md): seven verified results, including countability obstruction for disjoint open expansions and closed-map transport, CI 48456719340. P52 literature answer, not full construction in Lean.

- [P38 closed slice extension](FiberKernel/README.md): five audited results, CI 48457937593; Tychonoff spaces of weight <= continuum have separable closed extensions. General P38/P39 unresolved.
- [Compact-carrier and point-finite category compression](RelationalCertificates/README.md): five audited results, CI 48458698678; P26 partial reductions and translation of published category arguments.

- [Maximal independent star-kernel compression](FiberKernel/README.md): three audited results, CI 48459011983; countable extent implies discretely star-Lindelof, linked to P34/P35 via earlier feeble theorem.

- [Countable compactness exact law](RelationalCertificates/README.md): four new audits, CI 48459265519; weaker countably compact active carriers suffice for G-delta synchronization.

- [AC discrete-factor classification](CompactApprox/README.md): nine audited results, CI 48460232860 and 48460724096, arbitrary Hausdorff Y passes the indexed fan test iff discrete; compact factors iff finite.
- [Finite-fiber arbitrary-test realization](RelationalCertificates/README.md): six audited results, CI 48460465048, including weak perfection preservation by continuous open finite-to-one surjections.

- [P38 exact relative star criterion](FiberKernel/README.md): seven audited results, CI 48461133601. Compact slice construction is star-Lindelof iff its ambient trace satisfies relative star compression; full existence characterization in terms of compact carriers by standard compactification crosswalk, not general P38 classification.

- [Ordered dense-trace repair (P26)](../P26/README.md): eight audited statements, [CI 48463471888](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888); full original P26 solved in the defining convex-basis formulation, superseding the earlier partial reductions.

- [P29 convex maximal-chain and partition certificates](../P29/README.md): nine verified results, CI 48466298369; complete written characterization, exact formal bridge to ordered trees still in progress.

- **P29 tree/order bridge:** seven further standard-axiom audits, [CI 48467364459](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48467364459); countable carrier iff, explicit maximal-branch realization and lexicographic order. Arbitrary-tree necessity bridge remains written.
- **P52 layer assembly:** four verified lemmas, [CI 48469312657](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48469312657), in [DisjointTraces/DisjointTraces.lean](DisjointTraces/DisjointTraces.lean), namespace LayeredRepair; not a formal existence proof of the required space.

- **Monotone and Souslin repair, P28:** sixteen standard-axiom audits [CI 48470528125](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48470528125), including CCC GO hereditary Lindelofness, exact coarser-order SH transfer, F-sigma monotone inheritance, P10 and P14 under SH, and P28 countable-carrier obstruction for uncountable orders. General P10 converse and P14 still require the nonseparable Gruenhage construction.

- P29 integrated ordered tree characterization: [CI 48476586732](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732). [Canonical proof](../P29/README.md). P28 uncountable case now gives an actual OrderedRepresentation, not only an abstract carrier. FiniteConflict four color lemmas [CI 48471058230](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48471058230) archived as general combinatorial tools; P52 is a prior published solution and deprioritized.

- **P28 convex quotient criterion:** [six audited results](RelationalCertificates/README.md), CI 48477458303. Exact height-two nondegeneracy iff plus uncountable P29 transfer; not full classification.

- **P28 graft and P27 diagonal transfer:** fourteen new standard-axiom audits, [CI 48480162033](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48480162033), [details](RelationalCertificates/README.md). P27 [written affirmative argument](../P27/README.md) with two external classical results. P28 general unresolved.

- **Countable coordinate compression (P35):** [written proof and verified central theorem](../P35/README.md), CI 48485220106, nine clean audits; arbitrary full-countable-trace subspace of compact product with countable cylinder bases is 2-starcompact. Continuous-image transfer verified. External group structure bridges explicit.

**P1011(b), earlier Lawson case, superseded by the general solution:** [six verified CCC transfer theorems](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48486752298), [documentation](SourceOrbits/README.md). This case assumes a second-countable Lawson semilattice of idempotents and CCC maximal groups. The later general solution was verified in CI 48607032133.

- **P1011(a,c) matrix-unit cube:** [complete counterexample](../P1011/README.md), P1011(a) and ordinary P1011(c): verified negative ZFC answers by the concrete compact inverse semigroup of five-element matrix units with singleton-supported off-diagonal elements. [CI 48490684882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882) SUCCESS, 17 standard-axiom audits, exact main archive 3c91ba487751d95c311dcf7d6365f1328d3f7e5e. Both CCC and separability of C fail to transfer to S, even with all maximal groups trivial and E separable Lawson. Hereditary (c) and general (b) were subsequently verified in CI 48595673240 and 48607032133; (d) has a six-class written counterexample.
- **P34 exact countable-fiber lifting:** four standard-axiom audits [CI 48490262673](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490262673), [details](RelationalCertificates/README.md). General P34 unresolved.

- **P34 compact lifting and skeletal exclusion:** twelve standard-axiom audits [CI 48582027496](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48582027496), [details](RelationalCertificates/README.md). Countable compactness characterized by all split compact presentations; skeletal product presentations excluded for any P34 counterexample. General problem remains open.


**P1011(d) — negative ZFC answers for all six classes:** [written proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011d.md), [formal core CI 48587755082](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48587755082). Fragmentability, RN and countable-support embedding obstructions are checked in Lean; Eberlein, Gul'ko and Rosenthal class bridges remain written. All four lettered questions now have mathematical answers; (b) and hereditary (c) were subsequently verified, while the specified (d) bridges remain written.


## General sigma-product compression — verified

CI [48588698830](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48588698830), job 149302248124, commit fa834ed36ad615b9be2c4c62bcf0cae50a7444b7, exact blob ed8ec85ae60c5c7d539f887f346be3f10b5e0444. All three new audits standard axioms only: sigma_countable_factor, sigma_separable_fragments, sigma_separable_secondCountable. A continuous injective countably-supported real coordinate map on a separable space factors injectively through countably many coordinates; on compact X this gives second countability. Classical separable Corson compression.

- **P28 extremal branch lemma (partial):** [CI 48590580198](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48590580198), four clean axiom audits. [Details](RelationalCertificates/README.md). General P28 unresolved.


## P1011(c), hereditary variant — concrete counterexample verified internally

[CI 48595673240](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48595673240) SUCCESS, job 149327494780, commit 60dc1e56f98487046d3fb245545c54076b086536, exact blob 84ad6cb70823d9c7f453a94de9aecd8bf0d1f0c7. All 37 printed JumpGroups/RelativeFiberWitness/OneSidedDensity/SplitCuts audits use propext, Classical.choice, Quot.sound only; 24 new since last green jump-group snapshot. No sorryAx dependency; CI grep command itself is not an axiom audit. Final explicit theorem SplitCuts.P1011c_hereditary has no extra hypotheses. It certifies a compact Hausdorff semigroup with continuous multiplication and inversion and unique inverse; every subset of its idempotent subtype is stable under multiplication, hence Lawson; that subtype and every diagonal group fiber are hereditarily separable; the entire semigroup is not separable. Written crosswalk: in a topological inverse semigroup the maximal group at e is exactly {x:xx⁻¹=x⁻¹x=e}; each idempotent occurs as target of itself, so the quantified diagonal fibers cover all maximal groups. This is a negative answer to the hereditary version as stated in the [2007 chapter Q1011(c)](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar), internally verified concrete construction, independent review unestablished. The older 2003 Clifford-positive assertion still needs reconciliation; full cited paper not obtained. P1011(b) was subsequently verified generally in CI 48607032133; (d) external bridges still written. See [P1011c-hereditary.md](../P1011/P1011c-hereditary.md) for proof and scope.


## P1011(b) — unrestricted affirmative solution, verified 2026-12-10

[Complete proof and exact statement crosswalk](../P1011/P1011b.md). [CI 48607032133](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48607032133), job 149368716349, commit f0c7d4954ae971abf0470d85768a95355d7dd907, blob e419afd5e48b1dd1ad84ae6a593641479c6f6752, archived verbatim on main in 7b253e62b4b7c3c45194bde930a469543fa63172. Integrated theorem InverseFiber.P1011b_general proves CCC from compact Hausdorff topological inverse semigroup and second-countable idempotents alone. Conjugation reduction and actual compact Clifford centralizer, same idempotent embedding, local finite translate covers, normalized Haar, finite-meet capacity and final theorem all audited without sorryAx. No Lawson or group metrizability. This supersedes the earlier partial/pending status of (b); Banakh 2003 full text unavailable; Clifford-(c) discrepancy is separate.


## P62–P63 — universal consonance detector classification verified (literature-assisted)

[CI 48608685669](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48608685669), job 149374701196, exact source commit c7d1cbe2246821c646c660085c209f58735f596d, blob 572f445a0ee92489cb33617518748c884333c37b, archived in main 076b7f1b7a3eeae31e74fd88fe33a3957bb6e678. Ten new standard-axiom audits, full file green. Topology equality iff finite certificate compression; open embedding preserves consonance in restriction direction; generic point makes all tests trivial or singleton for targets with symmetric specialization. Integrated universal_detector_characterization iff SierpinskiPair for every domain in witness universe, assuming hx : ¬ Consonant X (external known Q witness from printed book p.19; not internally formalized). Printed Q8 p.18 imposes no separation restrictions; p.17 explicitly defines compactness without separation; written pair/subspace and partition topology crosswalk. P62 general iff and P63 exact Alexandroff case mathematically closed; not claim self-contained Lean proof of Q dissonance. [Proof](../P62-P63/README.md). P76 partial only; R case for completely regular domains is published (Dolecki–Mynard Prop.2.4).


### Verified extension — current status

CI [48613010048](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48613010048), job 149390188522, exact source commit `a9841c13eef3f4677cec54c701564d201791c0fc`, blob `7a639aa0c36546bec5733c38d8990c5a4afc7ac9`. Full file passed; all six new axiom audits are `propext`, `Classical.choice`, `Quot.sound` only. Initial run 48612187589 failed on membership cast in CommonQuotient and is superseded.

- P28: `no_bounded_self_copy`, `P28_cofinal_wellorder`, `cofinal_sequence_of_enumeration`, `P28_enumerated_wellorder_no_max`. Actual ordered-tree conclusion under the stated hypotheses; the formerly written enumeration and omega-alternative bridges are now verified in CI 48615372454. General scattered and arbitrary real orders remain open.
- P365: `CommonQuotient.closed_surjective_gdelta_iff` and `CommonQuotient.common_quotient_diagonal`. The compact quotient metrization conclusion uses the classical Sneider theorem externally. The full Woodin (*) question remains open in this audit. Neither result increases the count of solved numbered problems.
- Exact source archived in `solved/derived/RelationalCertificates/RelationalCertificates.lean`. Proof, hypothesis-removal counterexamples and candidate selection: [cycle note](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/research/ch16-common-quotient-and-P28-cofinal.md).


## Certified family closures (current status)

[CI 48615372454](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48615372454) SUCCESS, job 149398665176, source [commit af3844c](https://github.com/luiscnoguera/Topology-Open-Problems/commit/af3844ce56f0712bfa799fd89548ab9e3feb834b), exact blob `23b47acf423e25884078f481026ecb18aafe2393`. Whole file verified with all 16 new theorem audits using only `propext`, `Classical.choice`, `Quot.sound`; no sorryAx. Earlier failures 48614506212, 48614815963, 48615044508 and 48615184408 superseded. Prior main aggregate 48613629602 now SUCCESS.

- **P28, complete family classification, not full numbered problem:** nonempty real well-orders admit the nondegenerate ordered branch representation iff neither type 2 nor omega; for reverse well-orders iff neither type 2 nor omega-star. Singleton is positive only when the empty tree and its empty maximal branch are permitted; a nonempty tree is impossible. Integrated `BranchCategory.WellOrderClassification.wellorder_classification` and `dual_wellorder_classification` need only nonemptiness and well-foundedness of < or >, respectively. Rational successor gaps supply countability and Nat.Subtype.orderIsoOfNat identifies the infinite image, with no added enumeration or no-N-embedding hypotheses. The positive ordinal cases are prior art, Funk–Lutzer Prop.5.1–5.2. [Full proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/derived/RelationalCertificates/P28WellOrders.md).
- **P76, complete clopen-basis family, not full numbered problem:** `FunctionCertificates.clopen_domain_detector` proves compact-open=Isbell iff consonance for clopen-basis domains and every target with a nontrivial open; `clopen_universal_detector` gives the sharp target classification over such domains, conditional on one clopen-basis dissonant witness. The concrete Q witness uses published nonconsonance (book p.19) and the elementary written irrational-endpoint clopen basis argument. The forward equivalence for individual domains has no such external premise. [Full proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/derived/RelationalCertificates/P76Clopen.md).
- Source archived byte-identically in `solved/derived/RelationalCertificates/RelationalCertificates.lean`. P28 and P76 stay partial in the numbered inventory. No new numbered solution counted. Coverage unchanged (9 of 70 chapters with partial statement-level work; zero complete). P365 remains a partial obstruction, not revisited this cycle.


### Finite mixed orders, scalar masks and clopen quotients

- [P28 finite mixed sums](RelationalCertificates/P28FiniteMixedSums.md): complete family classification, including grafts of one-sided blocks.
- [P76 scalar masks](RelationalCertificates/P76ScalarMasks.md): completely regular domains and distinguishable-path targets.
- [P374 clopen quotient](RelationalCertificates/P374ClopenQuotient.md): reconstruction of the published equivalent witness, not the forcing solution.


- [P28 scattered real orders](RelationalCertificates/P28Scattered.md): complete scattered family, using Hausdorff decomposition and inductive certificate theorem.


- [P28 complete countable classification](RelationalCertificates/P28CountableClassification.md): countable nonscattered obstruction by branch avoidance, exact forbidden-copy equivalence with Q, and positive scattered family using classical Hausdorff decomposition. Not full P28.


- [P28 embedding-rigid Bernstein orders](RelationalCertificates/P28RigidBernstein.md): positive uncountable family outside P29; verified quotient and no-countable-tree theorems, written ZFC existence, published countable-node reduction.


- [Target retracts preserve concordance](../P65-P67/README.md): postcomposition is continuous for both Isbell and greatest splitting, with exact pullback for retracts. The counterexample transfers to all targets having a nonconcordant retract.

- [P68: totally disconnected targets excluded](RelationalCertificates/P68-totally-disconnected.md): constant-function obstruction, partial result.

- [P77: metric concordance](RelationalCertificates/P77MetricConcordance.md): complete metric-domain equivalence for real targets and targets retracting onto R, conditional on the published Jordan implication.
- [P68: generic-point transfer](RelationalCertificates/P68GenericPoint.md): all T1 targets excluded as universal detectors on unrestricted domains; published nonconcordance witness explicit. General P68 unresolved.

- [Chapter 49 Q5.3 — exact robust persistence certificates](RelationalCertificates/Ch49RobustPersistence.md): finite-order envelope realization and binary dual uniqueness verified; closed-surface minimum-cost formula proved in writing and exhaustively tested on small meshes. Partial model of Q5.3, not complete reconstruction.

- [Chapter 49 Q5.3 — two independent persistent cycles](RelationalCertificates/Ch49JointPersistence.md): exact instance-specific minimum inspection cost by joint support and three nonzero combinations, at most six late filling obligations, arbitrary simplex readings. Partial model of Q5.3.

- [Chapter 49 Q5.3 — arbitrary fixed persistent cycles](RelationalCertificates/Ch49RankPersistence.md): full augmented signature rank, optimal cost-ordered independent-row scan with guaranteed birth, homogeneous late simplex cofaces, and exact abstract H1 module criterion under guaranteed skeleton. Partial model, not full reconstruction.

- [Chapter 49 Q5.3 — full abstract H1 persistence module](RelationalCertificates/Ch49ModulePersistence.md): exact penultimate-arrival criterion and minimum face-read cost with guaranteed skeleton, arbitrary simplex offers reduce to faces. All-degree extension and ambient obstruction in writing. Partial model of Q5.3.

- [Chapter 49 Q5.3 — robust geometric prism certificate](RelationalCertificates/Ch49PrismGeometry.md): tubular zero graphs with ambient isotopy, exact independent-box nodal test and linear-time minimum-cost path algorithm; conditional C^k tolerance estimates. Partial reconstruction family.

- [Chapter 49 Q5.3 — ambient field homotopy without a known tube](RelationalCertificates/Ch49AmbientHomotopy.md): convex smooth families with box sign/derivative margins and boundary exclusion, exact fixed-test Bernstein coefficient inspection cost, mixed observables complete for uniform regularity, and conditional Whitney flow bounds. Partial reconstruction family.

- [Chapter 49 Q5.3 — exact unique crossing without monotonicity](RelationalCertificates/Ch49UniqueCrossing.md): edge and adjacent-layer reduction, optimal weighted coverage; partial family.

- [Chapter 49 Q5.3 — compatible prototypes and certified persistence](RelationalCertificates/Ch49CompatiblePrototypes.md): robust reformulation, correlated measurement LP, simultaneous transport and finite ambient semialgebraic catalogue; partial constructive coverage.

- [Chapter 49 Q5.3 — complementary coverage and smooth cloud renderer](RelationalCertificates/Ch49Coverage.md): common C^0 offset renderer for reach-bounded connected hypersurfaces; theoretical finite-k smoothing and quantitative Whitney transfer with signed-distance bounds; independent correlated LP oracle. Conditional constructive coverage.

- [Q5.3 Common cloud components](RelationalCertificates/Ch49CloudComponents.md)
- [Q5.3 Reach pair transport](RelationalCertificates/Ch49ReachPairTransport.md)
- [Q5.3 Singular ideal transport](RelationalCertificates/Ch49IdealTransport.md)

- [Hilbert cube block commutator recovery](HilbertCubeBlockCommutator/README.md): double transposition lift, bilateral shift and dense block-action kernel; m992 complete written proof with five audited algebraic declarations ([run 49481527811](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49481527811)).

- [Uniform entourage recovery](UniformEntourageRecovery/README.md): common invariant-neighborhood witnesses, bi-invariant quotient metrics, five credited transfers in Chapter 38; four [audited declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941); external preprint dependency.

- [Dynamical product and common trapping block recovery](DynamicalProductRecovery/README.md): m1594 sufficient condition; m1596 marked-end cohomology and unbounded loss, partial. [Three scoped product/reversal declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49484100951).

- [Equivariant tail recovery](../../research/EquivariantTailRecovery/README.md): m966 alternative negative proof and m972 credited all-exponent transfer; [three scoped algebraic declarations audited](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358), written topology.

- [Two-letter scalar differences](../../research/EquivariantProfileRecovery/README.md): m979 and its metrizable-group extension, with [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49580673413); restricted m974 and m980 results are not counted.

- [Calibrated pairs and metric completions](../../research/EquivariantProfileRecovery/PAIR-TRANSFER.md): m1545–m1546, plus the necessary-and-sufficient pair-domination criterion for free abelian and free SIN actions; [five scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49583756998). The criterion is not asserted sufficient for the ordinary nonabelian Markov topology.

- [Signed pair dimension recovery](../../research/EquivariantProfileRecovery/SIGNED-PAIR-DIMENSION.md): exact characterization of dimension-zero ordinary Graev completions (m1532 subquestion); m1544 credited clopen-uniformity transfer; restricted m980 equivalence quotient criterion. [Four scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49586141726); written general arguments.

- [Mal'tsev parity recovery](../../research/EquivariantProfileRecovery/MALTSEV-PARITY.md): five complete written Chapter 66 answers m1552, m1555, m1556, m1557, m1558, plus the last clause of m1559 as a partial marginal. [Nine scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880); 50,000 finite regression cases.

- [Elementary difference rule expansion](../../research/EquivariantProfileRecovery/DIFFERENCE-RULES.md): finite-degree recovery for locally convex linearizable actions, pair-budget characterization of Abelian/Boolean retracts, and compactification pair saturation. [Possibility tree](../../research/EquivariantProfileRecovery/POSSIBILITY-TREE.md); [scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49592476683). m1562 registered. General m980 and m1568–m1569 remain pending.

- [Split difference recovery](../../research/EquivariantProfileRecovery/SPLIT-RECOVERY.md): reversible m980 reduction and compact/k-omega witness cases; m974 restricted universality and total-variation obstruction; m1569 pair-atom reconstruction in the trivial-action case. No numbered closures. [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49600363565).

- [Spherical pair selection](../../research/EquivariantProfileRecovery/SPHERICAL-RECOVERY.md): m1560 on S^5, with [five scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49614866615) and written topological proof.

- [Canonical action recovery](../../research/EquivariantProfileRecovery/CANONICAL-ACTION.md): m1570, three exact extremality tests; completion-core transfers for m1568–m1569, m974 and m980; m1561 uniformity obstruction. [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49617573363). Only m1570 registered.

- [Dendroid fixed-point recovery and scalar-height deductions](../../research/ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md): five project proofs with credited antecedents; written, no new Lean audit.

- [Third adaptive Proof Tools round](../../research/ProofToolsCommon/ROUND-3.md): m844 and m848 complete written character-recovery deductions; nine partial routes. [Exact regression](../../research/ProofToolsCommon/round3_checks.py). No new Lean audit.

- [Countable-support recovery and fourth-round transfers](../../research/ProofToolsCommon/ROUND-4.md): m854, sufficient-condition theorem; partial criteria for other questions. m742 is a direct literature answer. Written arguments and finite checks, no new formal audit.

- [Constant-tail quotient and graph recovery](../../research/ProofToolsCommon/ROUND-5.md): m855–m857, three written sufficient-condition answers with explicit ZFC examples and exact graph tests; partial m866 and m8. Finite regression, no new Lean audit.

- [Common ultrafilters, finite-fibre thresholds and uniform norm recovery](../../research/ProofToolsCommon/ROUND-6.md): m858 complete credited deduction; nine partial cases; 842,690 finite checks. No new Lean audit.

- [Small-fibre recovery and finite tree lifting](../../research/ProofToolsCommon/ROUND-8.md): m688 complete credited deduction; m695 finite-tree subclass and other partial results. Wright's m690/m698 external answers separate. No new Lean audit.

- [Finite-rank difference kernels](../../research/ProofToolsCommon/ROUND-9.md): m839 exact written criterion, four related realization tests, universal fan obstructions; 8,128 finite checks. No new Lean audit.
