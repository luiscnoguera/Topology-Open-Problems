# Topology Open Problems: A Research Program

We solve problems from *Open Problems in Topology II* and reuse proof tools across the book. [Credits for the methods we use](CREDITS.md).

Entries follow the order of appearance in the book. Chapter 49 Questions 5.3 and 5.5 use the authors' question numbers; neither has a separate marginal ID in the volume preprint, so both are listed outside the 1,613-item counter.

**Volume II progress · 1,613 numbered items in the complete prepublication**

![Progress: 312 project resolutions, 105 external-only decisions, and 1,196 with no closure recorded here, out of 1,613 numbered items](assets/progress.svg)

<sub>[Pending questions](research/pending-inventory/README.md) · Project proofs with published antecedents appear under Our solutions; each marginal counts once. [Both-proof index](research/DUAL-SOLUTIONS.md). The blue segment includes questions not yet checked in the literature. [Counting method, edition limits, and statement crosswalk](research/PROGRESS-DENOMINATOR.md).</sub>

## Browse the project

| What you want to find | Where to start |
|---|---|
| A numbered item in the book | [Problems by number](research/PROBLEMS-BY-NUMBER.md) |
| A project proof and its verification notes | [Our solutions](solved/ours/README.md) |
| Questions answered with the same proof step | [Answers by proof tool](solved/ours/BY-METHOD.md) |
| The argument behind a reusable step | [Proof Tools We Found](PROOF-TOOLS.md) |
| Published answers and work still in progress | [Literature answers](solved/previous/README.md) · [Partial results](research/PARTIAL-RESULTS.md) |

Verification varies by entry: some answers are formalized in Lean 4; others are written proofs with specific Lean-checked steps or use cited results. Follow the individual proof for its exact scope.

## Our solutions

Project-developed proofs, distinct alternative arguments and verified reconstructions belong here even when the conclusion was published previously. Published antecedents and shared methods are credited in the manuscripts and the [proof provenance index](research/DUAL-SOLUTIONS.md). Count each marginal once. Literature-only answers are listed separately.

Each group names the proof step used in those solutions. Follow its heading for the argument, hypotheses and reuse examples. When a proof uses more than one tool, it is listed once under a main step. Case-specific arguments have their own proof links. This organization does not change the marginal count.

[Read the full tool catalog](PROOF-TOOLS.md) · [Solution index with verification links](solved/ours/README.md)

<details>
<summary>Expand the complete project proof list</summary>

### [Separating opposite colors by countable labels and open sides](PROOF-TOOLS.md#separating-opposite-colors-by-countable-labels-and-open-sides)

| Problem | Result |
|---|---|
| [P4](solved/P4/README.md) | Order characterization of separable metric cleavability by paired converging sequences. |
| [P5](solved/P5/README.md) | Order characterization of divisibility by open sets by one-sided convergence. |
| [P6](solved/P6/README.md) | Real cleavability iff separable metric cleavability and countably many nondegenerate components (at most). |

### [Transferring monotone covering properties to ordered subspaces](PROOF-TOOLS.md#transferring-monotone-covering-properties-to-ordered-subspaces)

| Problem | Result |
|---|---|
| [P10](solved/P10/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). |
| [P11](solved/P11/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). |
| [P12](solved/P12/README.md) | Conditional in ZFC: complete a Souslin line to a compact LOTS, then transfer hereditary Lindelöfness and first countability to apply Gruenhage’s theorem on every subspace. |
| [P14](solved/P14/README.md) | Affirmative in ZFC: recover hereditary Lindelöfness and first countability of every subspace, then apply Gruenhage’s theorem. |

### [Detecting the off-diagonal with countable cuts](PROOF-TOOLS.md#detecting-the-off-diagonal-with-countable-cuts)

| Problem | Result |
|---|---|
| [P18](solved/P18/README.md) — off-diagonal separability | A compact lexicographic counterexample |
| [P19](solved/P19/README.md) — Souslin spaces | Negative, using countable cuts off the diagonal |
| [P20](solved/P20/README.md) — off-diagonal rectangular cover | Affirmative in ZFC, combining published results |
| [m1544](solved/m1544/README.md) — Ch. 66 Q1.17 | Negative in ZFC for both clauses: pull back relative clopen neighborhoods of zero in the metric value set to a countable clopen uniformity base; Sipacheva's criterion and Kulesza's example contradict embeddability. Earlier direct Topology by Example answer credited. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49586141726). |

### [Closure steps and counterexamples to admissibility](PROOF-TOOLS.md#closure-steps-and-counterexamples-to-admissibility)

| Problem | Result |
|---|---|
| [P53](solved/P53/README.md) — greatest splitting topology | Direct finite-rectangle open-set criterion and exact saturation closure; certified derived characterization, based on P57 and classical continuous convergence. [`open_test`](solved/P53/P53RectangularClosure.lean#L19), [`closure_formula`](solved/P53/P53RectangularClosure.lean#L45). |
| [P54](solved/P54-P55/README.md) — regularity of the greatest splitting topology | Negative in ZFC. The project's Lean-certified sequentialization bridge applies Schröder's 2009 counterexample to the book question. [Lean bridge: `natural_closed_iff_compact_sequences`](solved/P54-P55/P54SequentialTransfer.lean#L172). |
| [P55](solved/P54-P55/README.md) — Tychonoffness of the greatest splitting topology | Negative in ZFC by the same transfer: the target is discrete and Tychonoff, but Schröder's function space is not regular. [Lean bridge: `natural_closed_iff_compact_sequences`](solved/P54-P55/P54SequentialTransfer.lean#L172). |
| [P56](solved/P56/README.md) — given-class test spaces | Exact characterization by mutual saturation and cofinal bad profiles, for both splitting and admissibility. Arbitrary fixed Y,Z; Lean book-level equivalence. [`P56_book`](solved/P56/P56P57Certificates.lean#L649). |
| [P57](solved/P57/README.md) — universal test spaces | Exact characterization by rectangular FIP saturation and centered-filter witnesses. Both predicates, arbitrary fixed Y,Z; Lean book-level equivalence. [`P57_book`](solved/P56/P56P57Certificates.lean#L657). |
| [P58 — classes closed under greatest splitting](solved/P58-P59/README.md) | Exact description by class intervals with a hitting condition. [Proof in Lean](solved/P58-P59/ClassRecovery.lean). |
| [P59 — class membership and admissibility](solved/P58-P59/README.md) | Exact description by class intervals with an evaluation condition. [Proof in Lean](solved/P58-P59/ClassRecovery.lean). |

### [Building an isolated-point extension from an omission ideal](PROOF-TOOLS.md#building-an-isolated-point-extension-from-an-omission-ideal)

| Problem | Result |
|---|---|
| [m59](solved/m59/README.md) | Ch. 3 Problem 7. Negative in ZFC: the two-valued Isbell space on the Arens contour is not regular, by the finite-deletion and full-row closure obstruction. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49209792940). |
| [m60](solved/m60/README.md) | Ch. 3 Problem 7. Negative in ZFC: the same Isbell space with a discrete two-point target is not Tychonoff. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49209792940). |
| [P71](solved/P71/README.md) | Alternative affirmative answer via the project’s sequential fan. |
| [P72](solved/P72-P73/README.md#failure-of-the-two-requested-properties) — point-countable type | Affirmative in ZFC: the sequential fan is real-harmonic but not of point-countable type. |
| [P73](solved/P72-P73/README.md#failure-of-the-two-requested-properties) — q-spaces | Affirmative in ZFC: the same real-harmonic fan is not a q-space. |
| [P83](solved/P82-P83/P83-COLUMNS.md) — point-countable cs*-networks | Negative in ZFC: a Fréchet column space without the uncountable fan. |

### [Testing function-space topologies on two values and finite patches](PROOF-TOOLS.md#testing-function-space-topologies-on-two-values-and-finite-patches)

| Problem | Result |
|---|---|
| [P62–P63 — consonance detectors](solved/P62-P63/README.md) | A characterization for domains with no separation assumptions |
| [P74 — harmonicity and consonance](solved/P74/README.md) | Z-harmonicity implies consonance for every domain exactly when Z contains a Sierpiński subspace. One domain witnesses every failure. [`classification`](solved/P74/Classification.lean#L12). |
| [P76 — consonance](solved/P76/README.md) | For a domain with a clopen basis, every nonindiscrete target detects consonance. A separate sufficient criterion uses sequential convergence of clopen masks. [`sequential_consonant`](solved/P76/MaskConvergence.lean#L355) |

### [Comparing fixed-target tests with local compactness conditions](PROOF-TOOLS.md#comparing-fixed-target-tests-with-local-compactness-conditions)

| Problem | Result |
|---|---|
| [P77 — concordance](solved/P77-P78/README.md) | For a Z-concordant domain, concordance is equivalent to corecompactness. [`P77_assuming`](solved/P77-P78/Domain.lean#L520). |
| [P78 — harmonicity](solved/P77-P78/README.md) | For a Z-harmonic domain, harmonicity is equivalent to having a basis of compact neighborhoods at every point. [`P78_assuming`](solved/P77-P78/Domain.lean#L524). |

### [Recovering one presentation from return patches and colored rectangles](PROOF-TOOLS.md#recovering-one-presentation-from-return-patches-and-colored-rectangles)

| Problem | Result |
|---|---|
| [P79 — real harmonicity](solved/P79/README.md) | Full-scope characterization by a common source map satisfying both certificates. [Proof in Lean](solved/P79/P79CommonPresentation.lean). |
| [P80 — real consonance](solved/P80/README.md) | Full-scope characterization by return-patch maps. [Proof in Lean](solved/P80/P80ReturnPatches.lean). |
| [P81 — real concordance](solved/P81/README.md) | Exact characterization for arbitrary spaces by maps from regular locally compact sources, using finite colors and cover-tree certificates. [`P81_cover_book`](solved/P81/P81CoverBook.lean#L162). |

### [Reindexing coarse covers with one scale budget per stage](PROOF-TOOLS.md#reindexing-coarse-covers-with-one-scale-budget-per-stage)

| Problem | Result |
|---|---|
| [P1003](solved/P1003/README.md) | Alternative product proof via P1004’s ordinal obstruction calculus. |
| [P1004](solved/P1004/README.md) — products and transfinite dimension | An explicit uniform ordinal bound |
| [P1006](solved/P1006/README.md) — proper Nagata metric | Affirmative: explicit separated proper-net adaptation and audited proper target; Higes–Mitra's laminar metric method credited; numbering caveat retained. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663). |
| [P1007](solved/P1007/README.md) | Alternative coarse characterization of asymptotic dimension by an integer-valued metric. No preservation of the original topology is claimed. |

### [Splitting a growing budget into two bounded phase tests](PROOF-TOOLS.md#splitting-a-growing-budget-into-two-bounded-phase-tests)

| Problem | Result |
|---|---|
| [m116](solved/m116/README.md) — Ch. 5 Q8, C*- versus C-embedding of infinite products | Affirmative in ZFC: delayed two-channel tail oscillation yields continuous domination. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49163402558). |
| [m118](solved/m118/README.md) — Ch. 5 Q10, P^γ-embedding of products | Affirmative in ZFC for every infinite γ, by m116 and the book's proved transfer. |

### [Collapsing an endpoint variation by a closed equivalence relation](PROOF-TOOLS.md#collapsing-an-endpoint-variation-by-a-closed-equivalence-relation)

| Problem | Result |
|---|---|
| [m141](solved/m141/README.md) — Ch. 6 Q13, finite-valued USC images | Negative in ZFC via the three-point quotient of Avilés–Krupski's compactum. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49161159904). |
| [m142](solved/m142/README.md) — Ch. 6 Q14, compact metrizable-valued USC images | Negative in ZFC by the same counterexample; shared written proof and audited kernels. |

### [Writing selection principles as membership matrices](PROOF-TOOLS.md#writing-selection-principles-as-membership-matrices)

| Problem | Result |
|---|---|
| [m213](solved/m213-m214-m273/README.md#m213-both-consistency-directions) | Ch. 9 Q2.1(1). Relative independence: Scheepers versus finite gamma-to-omega selection; Peng's CH counterexample and Miller-model finite-power transfer, credited Peng and Zdomskyy. [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216). |
| [m214](solved/m213-m214-m273/README.md#m214-finite-capture-without-forcing-or-product-assumptions) | Ch. 9 Q2.1(2). Affirmative in ZFC: Hurewicz implies finite gamma-to-omega selection; indexed nested-interval reconstruction, credited Peng and Tsaban. [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216). |

### [Padding selections along closed layers](PROOF-TOOLS.md#padding-selections-along-closed-layers)

| Problem | Result |
|---|---|
| [m234](solved/m234/README.md) | Ch. 9 Q6.2 Sfin(Γ,Ω), Fσ heredity. Affirmative in ZFC; direct diagonal padding, with Orenshtein–Tsaban (2011), Corollary 2.4 credited. |
| [m235](solved/m235/README.md) | Ch. 9 Q6.2 S1(Γ,Ω), Fσ heredity. Affirmative in ZFC; direct diagonal padding, with Orenshtein–Tsaban (2011), Corollary 2.4 credited. |

### [Encoding countable cover tests by partial coordinate assignments](PROOF-TOOLS.md#encoding-countable-cover-tests-by-partial-coordinate-assignments)

| Problem | Result |
|---|---|
| [m239](solved/m239/README.md) | Ch. 9 Q6.5. Negative under CH. One chain modulo finite edits gives two γ-sets with non-Menger product. |
| [m240](solved/m240/README.md) | Ch. 9 Q6.6. Negative under CH, even for the square of one Gerlits–Nagy space built from m239. |
| [m244](solved/m244/README.md) | Ch. 9 Q6.10. Countable additivity of Sfin(Ω,Ω) in the Miller model and a two-summand obstruction under CH. |
| [m273](solved/m213-m214-m273/README.md#m273-reuse-the-project-counterexample-not-a-new-recursion) | Ch. 9 Q7.9. Relative independence: tagged gamma-set union separates omega from grouped omega selection under CH; equality under Borel's conjecture. Credits Miller–Tsaban–Zdomskyy and Laver. [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216). |

### [Encoding cover membership by a coordinate](PROOF-TOOLS.md#encoding-cover-membership-by-a-coordinate)

| Problem | Result |
|---|---|
| [m281](solved/m281-m284/README.md#m281) | Ch. 9 Q8.6. Negative in ZFC: a free-ultrafilter coordinate cover blocks hereditary omega-to-large splitting. Project reconstruction with credit to Tsaban (2004). |
| [m282](solved/m281-m284/README.md#m282) | Ch. 9 Q8.6. Negative in ZFC: the same coordinate cover blocks hereditary omega-to-omega splitting. Project reconstruction with credit to Tsaban (2004). |
| [m283](solved/m281-m284/README.md#m283) | Ch. 9 Q8.6. Relative independence: a counterexample under CH; consistency of hereditariness by Tsaban’s model. Project reconstruction with credit to Tsaban (2004). |
| [m284](solved/m281-m284/README.md#m284) | Ch. 9 Q8.6. Negative in ZFC: a tower coordinate cover has no gamma subcover. Project reconstruction with credit to Tsaban (2004). |

### [Scheduling additive cover requirements on finite blocks](PROOF-TOOLS.md#scheduling-additive-cover-requirements-on-finite-blocks)

| Problem | Result |
|---|---|
| [m308](solved/m308-m311/README.md#m308) | Ch. 9 Q12.5(1). Meager-additive products: grouped-cover allocation, credited Weiss (2009) and Zindulka (2019/2022). [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172). |
| [m309](solved/m308-m311/README.md#m309) | Ch. 9 Q12.5(2). Null-additive products: square-scheduled bounded rows and summable cubes, credited Weiss (2014) and Shelah (1995). [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172). |
| [m310](solved/m308-m311/README.md#m310) | Ch. 9 Q12.6(1). Meager-additivity under binary pullback: three-cylinder transfer, credited Weiss (2009) and Zindulka (2019/2022). [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172). |
| [m311](solved/m308-m311/README.md#m311) | Ch. 9 Q12.6(2). Null-additivity under binary pullback: three-cylinder transfer and bounded rows from published Shelah–Weiss inputs; Zindulka (2026 preprint) prior answer credited. [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172). |

### [Forcing incompatible orders from alternating comparisons](PROOF-TOOLS.md#forcing-incompatible-orders-from-alternating-comparisons)

| Problem | Result |
|---|---|
| [m370](solved/m370-m384/README.md#m370) — Ch. 17 Q2, weak orderability | Negative in ZFC: an almost-disjoint tournament space with a continuous weak selection but no coarser linear-order topology. Alternating order comparisons; Hrušák–Martínez-Ruiz (2009), Theorem 2.7, credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). |
| [m371](solved/m370-m384/README.md#m371) — Ch. 17 Q3, locally compact weak orderability | Negative in ZFC: the same tournament Ψ-space is locally compact; the alternating comparisons obstruct every coarser linear-order topology. Hrušák–Martínez-Ruiz (2009) credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). |

### [Coding selections by disjoint finite Boolean blocks](PROOF-TOOLS.md#coding-selections-by-disjoint-finite-boolean-blocks)

| Problem | Result |
|---|---|
| [m420](solved/C23-MALYKHIN/README.md) — Ch. 23 Problem 1 (Malykhin) | Independent relative to ZFC: the project's m421 Boolean finite-block construction under CH gives a countable (hence separable) nonmetrizable Fréchet group; Hrušák–Ramos-García (2014) supply the affirmative consistency model. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49177745875). |
| [m421](solved/m421/README.md) | Ch. 23 Q1. Independent. Boolean finite-block construction under CH with simultaneous selection. Hrušák–Ramos-García supply the negative model. |
| [m1551](solved/m1551/README.md) — Ch. 66 Q1.24 | Independent relative to consistency of ZFC: the existential countable Malykhin formulation is answered by the existing m420/m421 proof and Hrušák–Ramos-García's opposite consistency model. Cross-reference, not a new mathematical theorem. [Existing scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49177745875). |

### [Pasting lifts along the turning points of a fold](PROOF-TOOLS.md#pasting-lifts-along-the-turning-points-of-a-fold)

| Problem | Result |
|---|---|
| [m512](solved/m512/README.md) | Ch. 30 Conjecture 5. Affirmative for metric finite-dimensional HI continua; false without metrizability. Explicit approximate interval-fold lifting and inverse-limit separation. [Shared local audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49396517289); complete written topology, external review invited. |
| [m513](solved/m513/README.md) | Ch. 30 Conjecture 6. Affirmative for metric n-dimensional HI continua: embedding in P^(2n+1); nonmetric counterexample. Same theorem as m512. [Shared local audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49396517289); complete written topology, external review invited. |

### [Separating size from shape in a cone](PROOF-TOOLS.md#separating-size-from-shape-in-a-cone)

| Problem | Result |
|---|---|
| [m582](solved/m582/README.md) | Ch. 32 Problem 11. Affirmative in ZFC for every n≥4 (indeed n≥2): F_n(I) is I × Cone(K_n) by extrema, normalized shape and an explicit square-triangle homeomorphism. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49378433891). |
| [m583](solved/m583/README.md) | Ch. 32 Problem 12. Affirmative in ZFC: for n≥3, arcs and simple m-ods are precisely the finite graphs with cone symmetric products. Published Illanes–Martínez-de-la-Vega–Michalik recognition theorem plus explicit finite-star recognition and radial cone reconstruction. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49382598450). |

### [Keeping a primitive cohomology class in a cyclic cover](PROOF-TOOLS.md#keeping-a-primitive-cohomology-class-in-a-cyclic-cover)

| Problem | Result |
|---|---|
| [m603](solved/m603/README.md) | Ch. 32 Problem 32. Affirmative in ZFC: an indecomposable one-dimensional continuum X with a monotone circle quotient of F_2(X), constructed by primitive-degree-preserving cyclic graph covers. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49393730913). |
| [m604](solved/m604/README.md) | Ch. 32 Problem 33. Affirmative in ZFC: the same indecomposable X is hereditarily unicoherent by the incompatible-sheet obstruction, while F_2(X) is not unicoherent. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49393730913). |

### [Recovering coordinates of an unordered set in separated regions](PROOF-TOOLS.md#recovering-coordinates-of-an-unordered-set-in-separated-regions)

| Problem | Result |
|---|---|
| [m610](solved/m610/README.md) | Ch. 32 Problem 39. Affirmative in ZFC: recover local connectedness and dimension one using separated finite-subset charts; a circle retract contradicts contractibility. Acosta–Hernández-Gutiérrez–Martínez-de-la-Vega credited. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49357490345). |
| [m613](solved/m613/README.md) | Ch. 32 Problem 42. Affirmative in ZFC: finite-subset charts recover a dense triod-free manifold, and boundary recognition excludes genuine two-ended compactifications. Illanes–Martínez-Montejano credited. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49357490345). |
| [m614](solved/m614/README.md) | Ch. 32 Problem 43. Negative in ZFC by the separated K5 × K5 chart and Skopenkov's nonembedding theorem; project reconstruction with published ingredients credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569). |

### [Replacing a fixed prefix by a tail](PROOF-TOOLS.md#replacing-a-fixed-prefix-by-a-tail)

| Problem | Result |
|---|---|
| [m633](solved/m633/README.md) | Ch. 33 Problem 9. Necessary-and-sufficient Kelley criterion for ordinary compact metric inverse limits using stable stage images, uniform projected marked-continuum tests and cofinal diagonal recovery. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49349958564). |
| [m634](solved/m634/README.md) | Ch. 33 Problem 10. Affirmative in ZFC for all permutation maps: stabilized finite Markov vertex counts yield component lifts and cofinal Kelley witnesses. Beane (2008) credited for the published answer; independent written proof. [Direct local Lean check](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49353938976/job/151882472474). |
| [m635](solved/m635/README.md) | Ch. 33 Problem 11. Negative in ZFC: no stationary upper-semicontinuous interval inverse limit is a 2-cell. Fixed-prefix tail-slice reconstruction of Nall's published result, without a surjectivity assumption. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49349958564). |

### [Replacing joint continuity by tests of oscillation](PROOF-TOOLS.md#replacing-joint-continuity-by-tests-of-oscillation)

| Problem | Result |
|---|---|
| [m1142](solved/m1142/README.md) | Ch. 50 Q8.2. Namioka spaces characterized by finite incidence tests on open cuts and dense small oscillation. |
| [m1143](solved/m1143/README.md) | Ch. 50 Q8.3. Co-Namioka compacta characterized by adjacent cells of Boolean partitions. |

### [Adding a non-eigenfunction class to a torus factor](PROOF-TOOLS.md#adding-a-non-eigenfunction-class-to-a-torus-factor)

| Problem | Result |
|---|---|
| [m1057](solved/m1057/README.md) | Ch. 46 Q4. Negative in ZFC: a large multiple of a Penrose Kronecker factor plus a circle map representing a non-eigenfunction cohomology class gives a torus bundle not homotopic to any Kronecker factor. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49211890992). |
| [m1058](solved/m1058/README.md) | Ch. 46 Q5. Negative in ZFC: the same Penrose torus bundle has totally disconnected fibers and the original tiling flow has pure point discrete spectrum. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49211890992). |

### [Making a deformation stay in a fiber and stop on target](PROOF-TOOLS.md#making-a-deformation-stay-in-a-fiber-and-stop-on-target)

| Problem | Result |
|---|---|
| [m621](solved/m621/README.md) — Ch. 32 Problem 50 | Negative in ZFC: S^1 is not contractible yet its marked-pair copy is a strong deformation retract of F_2(S^1), via the explicit symmetric sum/product segment interpolation. Morton (1967) credited; no priority claim. Complete written proof; audited interpolation/stopping kernels and independent detector replay. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49320234107). |
| [m802](solved/m802/README.md) — Ch. 37 Question 27 | Affirmative in ZFC: a continuous minimum Whitney increment and joint inclusion-increasing expansion yield a strong deformation retract onto the ample subcontinua of every homogeneous metric continuum. Effros and Prajs–Whittington credited; complete written proof; audited moving minimum/stopping kernels and independent detector replay. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49320234107). |

### [Recovering a point from the family of continua through it](PROOF-TOOLS.md#recovering-a-point-from-the-family-of-continua-through-it)

| Problem | Result |
|---|---|
| [m622](solved/m622/README.md) | Ch. 32 Problem 51. Negative in ZFC by marked-point inverse Lipschitz recovery and graph isometry; published answer of Pellicer-Covarrubias credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569). |
| [m623](solved/m623/README.md) | Ch. 32 Problem 52. Negative in ZFC by the same marked-point recovery for every finite connected graph; published answer of Pellicer-Covarrubias credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569). |

### [Reconstructing a dendrite map from marked cuts](PROOF-TOOLS.md#reconstructing-a-dendrite-map-from-marked-cuts)

| Problem | Result |
|---|---|
| [m691](solved/m691/README.md) | Ch. 35 P4 (chaotic and strongly chaotic). Structural necessary-and-sufficient countable marked betweenness criteria via finite-cut cells, gap-free order embeddings and small-arc recovery. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49340455330). |
| [m692](solved/m692/README.md) | Ch. 35 P4 (rigid and strongly rigid). Structural necessary-and-sufficient countable branch-betweenness criteria via automorphisms and gap-free order injections, using the same small-arc recovery. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49340455330). |

### [Lifting small arcs through light fibers](PROOF-TOOLS.md#lifting-small-arcs-through-light-fibers)

| Problem | Result |
|---|---|
| [m693](solved/m693/README.md) | Ch. 35 P5. Exact maximal light-map class for the five lifting equivalences: confluence over arcs (equivalently over locally connected subcontinua in compact metric spaces). Direct shrinking-component proof; Charatonik–Krupski credited. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940). |
| [m694](solved/m694/README.md) | Ch. 35 P6. Pointed dendrite lifts characterize the same maximal class; necessity uses arcs, sufficiency reduces to a light open restriction. Full written reconstruction. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940). |

### [Extending arc dynamics by a retraction](PROOF-TOOLS.md#extending-arc-dynamics-by-a-retraction)

| Problem | Result |
|---|---|
| [m699](solved/m699/README.md) | Structural characterization in ZFC for the printed Omega(f)=P(f) definition: no nondegenerate dendrite, singleton only if permitted. The classical Collas–Klein interval odometer transfers along an arc retraction. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599). |
| [m701](solved/m701/README.md) | Negative in ZFC: the classical Collas–Klein affine Cantor odometer on an arc has countable P(f) and continuum-sized Omega(f). Explicit digit and gap proof. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599). |

### [Recovering a finite branch skeleton from maps in both directions](PROOF-TOOLS.md#recovering-a-finite-branch-skeleton-from-maps-in-both-directions)

| Problem | Result |
|---|---|
| [m704](solved/m704/README.md) | Ch. 35 P16. A dendrite is monotonically isolated iff its branch set is finite. Direct finite branch-skeleton reconstruction; infinite direction is Theorem 8.1 of Martínez-de-la-Vega–Mouron (2016), credited. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49332110056). |
| [m705](solved/m705/README.md) | Ch. 35 Conjecture 3.7. Affirmative in ZFC: finite branch points characterize monotone isolation. Same proof as m704, distinct printed marginal, not an independent theorem. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49332110056). |

### [Recovering continuous maps from finite tables](PROOF-TOOLS.md#recovering-continuous-maps-from-finite-tables)

| Problem | Result |
|---|---|
| [m709](solved/m709/README.md) | Ch. 35 Problem 20. Contractions characterized by finite distance graphs with two prescribed boundary layers. |
| [m716](solved/m716/README.md) | Ch. 35 Problem 26. Hereditary contractibility characterized by stacks over Cauchy sequences of connected samples. |
| [m722](solved/m722/README.md) | Ch. 35 Problem 30. Deformation retractions characterized by finite subset stacks with fixed singleton columns. |
| [m723](solved/m723/README.md) | Ch. 35 Problem 31. Hyperspace retractions characterized by finite subset colorings with prescribed singleton values. |
| [m725](solved/m725/README.md) | Ch. 35 Problem 33. Metric continua admitting a mean characterized by full cliques on unordered pairs. |
| [m726](solved/m726/README.md) | Ch. 35 Problem 33. Dendroid case of the unordered-pair clique criterion, with unrestricted output vertices. |
| [m732](solved/m732/README.md) | Ch. 35 Problem 38. The same clique criterion for smooth dendroids, without internality or associativity. |
| [m735](solved/m735/README.md) | Ch. 35 Problem 40. Selectible dendroids characterized by controlled vertex choices on proximity-connected subsets. |
| [m736](solved/m736/README.md) | Ch. 35 Problem 40. Fan case of the internal finite selection criterion. |
| [m751](solved/m751/README.md) | Ch. 36 Problem 3.6. Three orbits for a ray compactification iff the remainder is nondegenerate and passes marked matching. |
| [m753](solved/m753/README.md) | Ch. 36 Problem 3.8. Unique-cut two-orbit continua characterized by a cut, a noncut and a simultaneous matching test. |
| [m754](solved/m754/README.md) | Ch. 36 Problem 3.9. Pointed 2-homogeneity characterized by two simultaneous marks on finite nets. |
| [m773](solved/m773/README.md) | Ch. 36 Problem 5.11. Two orbits on full, component-bounded and finite hyperspaces characterized by finite matching tests. |
| [m774](solved/m774/README.md) | Ch. 36 Problem 5.11. Exactly m orbits for each m > 1 characterized by lower and upper matching tests on hyperspace codes. |

### [Making an arc unavoidable by a cut that respects the quotient](PROOF-TOOLS.md#making-an-arc-unavoidable-by-a-cut-that-respects-the-quotient)

| Problem | Result |
|---|---|
| [m747](solved/m747/README.md) | Ch. 35 Problem 49. Affirmative in ZFC: a labelled interval quotient with a non-Borel endpoint set. Nikiel–Tymchatyn (1991) credited; saturated-cut reconstruction. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49324494279). |
| [m750](solved/m750/README.md) | Ch. 35 Problem 51. Negative in ZFC: two disjoint closed shore sets with nonshore union by alternating folds. Bobok–Marciňa–Pyrih–Vejnar (2014) credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49324494279). |

### [Detecting orbit classes using invariant subsets](PROOF-TOOLS.md#detecting-orbit-classes-using-invariant-subsets)

| Problem | Result |
|---|---|
| [m756](solved/m756/README.md) | Ch. 36 P3.13. Affirmative in ZFC: an indecomposable circle-like continuum has exactly two orbits. Credited Pyrih–Vejnar cyclic pseudo-arc-block reconstruction with atomic fibre recovery and compatible rotations. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49336672419). |
| [m758](solved/m758/README.md) | Ch. 36 Problem 3.18. Cut-free two-orbit finite graphs classified by vertex and unoriented edge transitivity after reduction. |
| [m763](solved/m763/README.md) | Ch. 36 Problem 4.17. Twice-coned nonsimply connected manifold homology spheres have two-orbit cones. |
| [m764](solved/m764/README.md) | Ch. 36 Problem 4.18. Suspensions of closed connected manifolds with intermediate mod-two homology have exactly two orbits. |

### [Finite obstructions to factorization and descent](PROOF-TOOLS.md#finite-obstructions-to-factorization-and-descent)

| Problem | Result |
|---|---|
| [m821](solved/m821/README.md) — Ch. 39 Q1 | Negative in ZFC: a seven-point triquotient map onto five points has no nontrivial elementary first factor, even under continuous transfinite inverse-limit composition. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49411754654); complete written topology. |
| [m831](solved/m831/README.md) — Ch. 39 Q11 | Exact PrTop effective-descent criterion by closed-slice gluing on one fixed Stone space, with a counterexample to lifting alone. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49411754654); complete written topology. |

### [Replacing a fiber test by a finite union](PROOF-TOOLS.md#replacing-a-fiber-test-by-a-finite-union)

| Problem | Result |
|---|---|
| [m822](solved/m822/README.md) — Ch. 39 Problem 2 | Intrinsic effective descent criterion via two successive open-cover captures. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836); complete written deduction. |
| [m823](solved/m823/README.md) — Ch. 39 Problem 3 | Exact open-lattice assignment criterion with canonical U#=int K₁(U). [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836); complete written deduction. |
| [m825](solved/m825/README.md) — Ch. 39 Problem 5 | All finite and omega surjectivity classes via original-topology capture; pullback stability, strictness, sequential obstruction. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836); complete written deduction. |

### [Distinguishing ultrafilters by a set and its complement](PROOF-TOOLS.md#distinguishing-ultrafilters-by-a-set-and-its-complement)

| Problem | Result |
|---|---|
| [m824](solved/m824/README.md) — Ch. 39 | Intrinsic cut-closure criterion for domains where discrete fibrations are local homeomorphisms. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709); written topology and constructions. |
| [m827](solved/m827/README.md) — Ch. 39 | Negative in ZFC: a U-3-surjection fails effective descent by losing a prescribed joint ultrafilter. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709); written topology and constructions. |
| [m828](solved/m828/README.md) — Ch. 39 | Literal question negative; effective descent is the largest pullback-stable subclass, detected by zero-dimensional Hausdorff changes of base. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709); written topology and constructions. |
| [m829](solved/m829/README.md) — Ch. 39 | Negative in ZFC: a countable zero-dimensional discrete fibration with discrete-fibration Conv image need not be a local homeomorphism. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709); written topology and constructions. |

### [Restricting a witness to open charts and testing a numerical threshold](PROOF-TOOLS.md#restricting-a-witness-to-open-charts-and-testing-a-numerical-threshold)

| Problem | Result |
|---|---|
| [m830](solved/m830/README.md) — Ch. 39 Q10 | Exact effective étale descent criteria for arbitrary spaces: bounded open kernel-pair atlases and open-presentation tests for literal monadicity. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416173040); complete written proof. |
| [m832](solved/m832/README.md) — Ch. 39 Q12 | Exact exponentiability criterion in App for objects and arbitrary morphisms via a single dependent half-line probe and active numerical thresholds. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416173040); complete written proof. |
| [m833](solved/m833/README.md) — Ch. 39 Q13 | Exact effective descent criterion in App by approximate weighted joint two-edge ultrafilter lifting. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416173040); complete written proof. |

### [Moving along suspension roofs with the same return dynamics](PROOF-TOOLS.md#moving-along-suspension-roofs-with-the-same-return-dynamics)

| Problem | Result |
|---|---|
| [m1060](solved/m1060/README.md) | Ch. 46 Q7. Affirmative in ZFC for changes of the two prototile lengths: all Sturmian tiling flows of the same irrational slope are linearly equivalent, by continuous real-intercept recovery and an explicit suspension conjugacy. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210839124). |
| [m1063](solved/m1063/README.md) | Ch. 46 Q10. Negative in ZFC: every Sturmian tiling flow has a nonconstant continuous circle eigenfunction, via conjugacy to a constant-roof suspension. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210839124). |

### [Using a finite sign test inside a compact space](PROOF-TOOLS.md#using-a-finite-sign-test-inside-a-compact-space)

| Problem | Result |
|---|---|
| [m1159](solved/m1159/README.md) | Ch. 52 Q10(b). Independent relative to ZFC: ncs < gr in the random model, equality under CH. Direct general compact random-sign bound cov(N) ≤ gr. |
| [m1160](solved/m1160/README.md) | Ch. 52 Q10(c). Independent relative to ZFC: p < gr in the random model, equality under CH. Shared direct general compact random-sign proof. |

### [Encoding disjoint closed sets with two closed sets](PROOF-TOOLS.md#encoding-disjoint-closed-sets-with-two-closed-sets)

| Problem | Result |
|---|---|
| [m1345](solved/m1345/README.md) — Ch. 58 Q6 | Affirmative: all finite weak m-C classes and w-infinity-C coincide with wid on normal spaces; binary decoding. Fedorchuk–Osipov (2008) credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written proof. |
| [m1348](solved/m1348/README.md) — Ch. 58 Q9 | Affirmative: delete the countably many closed collisions to obtain a G_delta hull, then restrict the weak refinements and normal separations. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written proof. |
| [m1350](solved/m1350/README.md) — Ch. 58 Q11 | Affirmative: finite-dimensional collectionwise normal spaces are weak C-spaces by binary decoding of discrete closed systems. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written proof. |
| [m1367](solved/m1367/README.md) — Ch. 58 Q26 | Affirmative: all weak transfinite dimensions coincide; compression preserves essential trees and is injective on each essential family. Fedorchuk–Osipov credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written proof. |
| [m1368](solved/m1368/README.md) — Ch. 58 Q27 | Negative: dim_w2 = dim_w∞, by the same rank-preserving compression. Fedorchuk–Osipov credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written proof. |

### [Turning a fourth-power example into a square counterexample](PROOF-TOOLS.md#turning-a-fourth-power-example-into-a-square-counterexample)

| Problem | Result |
|---|---|
| [m1359](solved/m1359/README.md) — Ch. 58 Q18 | Negative in ZFC for all four clauses and every indicated class P: two successive squares detect failure of hereditary and strongly hereditary non-P. Levin (1995, 2013) and the chapter's Theorem 3 credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49444659902); written credited deduction. |
| [m1361](solved/m1361/README.md) — Ch. 58 Q20 | Negative in ZFC for all four clauses: a closed one-dimensional subset of the triple product obstructs one of two successive squares. Levin (2013) credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49444659902); written credited deduction. |

### [Forcing an exceptional fiber by crossing a height](PROOF-TOOLS.md#forcing-an-exceptional-fiber-by-crossing-a-height)

| Problem | Result |
|---|---|
| [m1360](solved/m1360/README.md) — Ch. 58 Q19 | Negative in ZFC simultaneously for the indicated classes: a compact metric singular-height resolution is hereditarily non-P but contains a one-dimensional P-subspace. TBE, Rubin–Levin and Erdos dimension inputs credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49445957305); written proof. |
| [m1363](solved/m1363/README.md) — Ch. 58 Q22 | Negative in ZFC: the same compact metric resolution contains a one-dimensional subspace but every positive-dimensional compact subspace is strongly infinite-dimensional. TBE and classical inputs credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49445957305); written proof. |

### [Deleting lower-rank boundaries](PROOF-TOOLS.md#deleting-lower-rank-boundaries)

| Problem | Result |
|---|---|
| [m1371](solved/m1371/README.md) — Ch. 58 Q30 | Affirmative for nonempty compact metric spaces: dim_infty X ≤ Ind X, via Fedorchuk (2008), Theorem 2.15, countable boundary recovery, and the chapter's Theorem 9. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341); written credited deduction. |
| [m1372](solved/m1372/README.md) — Ch. 58 Q31 | Affirmative for every integer m≥3, not just some m: dim_m X ≤ Ind X for nonempty compact metric spaces, by the same credited transfer. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341); written credited deduction. |
| [m1373](solved/m1373/README.md) — Ch. 58 Q32 | Affirmative: Ind_m X = Ind_(m+1) X for all m, including the undefined rank convention, via Fedorchuk (2008) and countable boundary recovery. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341); written credited deduction. |
| [m1374](solved/m1374/README.md) — Ch. 58 Q33 | Affirmative: Ind X = Ind_infty X for all compact metrizable spaces, in the extended ordinal order. Fedorchuk (2008), Theorem 2.15, credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341); written credited deduction. |

### [Excluding compact witnesses by closing discrete subsets](PROOF-TOOLS.md#excluding-compact-witnesses-by-closing-discrete-subsets)

| Problem | Result |
|---|---|
| [m1411](solved/m1411/README.md) — Ch. 60 Q3.6, countable-tightness groups | Negative in ZFC for both AM and AD, by embedding the van Douwen space in a countable abelian topological group; [audited transfer](solved/m1411/GroupTransfer.lean). |
| [m1414](solved/m1414/README.md) — Ch. 60 Q3.9, countable regular AM-spaces | Negative in ZFC via van Douwen's nodec space; [audited closure transfer](solved/m1414/NodecTransfer.lean). |

### [Finding failure of openness with a finite observation](PROOF-TOOLS.md#finding-failure-of-openness-with-a-finite-observation)

| Problem | Result |
|---|---|
| [m1422](solved/m1422/README.md) — Ch. 60 Q5.1 | Negative in ZFC: the normal bicommutative marked-compact-set functor fails openness on a discrete 3-to-2 surjection. TBE-OP-0587 credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49452094993); written reconstruction. |
| [m1423](solved/m1423/README.md) — Ch. 60 Q5.2 | Negative even for open normal functors: the idempotent-measure functor fails open-bicommutativity on a two-by-two product; Zarichnyi (2010), Example 5.1, credited. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49452094993); written reconstruction. |

### [Recovering opens with two-point observers and forcing fiber symmetry](PROOF-TOOLS.md#recovering-opens-with-two-point-observers-and-forcing-fiber-symmetry)

| Problem | Result |
|---|---|
| [m1433](solved/m1433/README.md) — Ch. 61 BST 1 | Affirmative: every semispectral space admits an S-ification via the prime filters of its ICO lattice. Echi–Abdallahi (2011) and TBE-OP-4110 credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49457326474). |
| [m1434](solved/m1434/README.md) — Ch. 61 BST 2 | Exact criterion: JS-ifiable iff the T0 identification is compact Jacobson; the soberification is the reflection. Bouacida et al. (2003), Ayache–Echi (2005) and TBE-OP-4546 credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49457326474). |
| [m1435](solved/m1435/README.md) — Ch. 61 BST 3 | Exact criterion: the ICO-profile space is TD and its basic ICO opens are compact. Necessity follows from a cofinite-fiber symmetry obstruction forcing the universal arrow to be surjective. Echi (2000) credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49457326474). |

### [Changing Hausdorff dimension while transporting ambient properties](PROOF-TOOLS.md#changing-hausdorff-dimension-while-transporting-ambient-properties)

| Problem | Result |
|---|---|
| [m1452](solved/m1452/README.md) — Ch. 62 Q11 first clause: different dimensions of rigid Cantor sets | Affirmative in ZFC; every rigid ambient class in R³ realizes all dimensions in [1,3]. [Written proof and audited dimension kernel](solved/m1452/README.md). |
| [m1453](solved/m1453/README.md) — Ch. 62 Q11 second clause: dimensional detection of rigidity | Exact global dimension spectrum: below 1 excludes rigidity; every s in [1,3] occurs both rigidly and nonrigidly, even among wild sets. [Written proof and audited dimension kernel](solved/m1452/README.md). |
| [m1454](solved/m1454/README.md) — Ch. 62 Q12: minimum dimension of rigid Cantor sets | Affirmative in ZFC; minimum 1 in R³, attained by ambient realization. [Written proof and audited dimension kernel](solved/m1452/README.md). |
| [m1455](solved/m1455/README.md) — Ch. 62 Q13 first clause: different genus, same Hausdorff dimension | Affirmative in ZFC; genus-one and genus-two examples both have ambient images of dimension 1. [Written proof and audited dimension kernel](solved/m1452/README.md). |
| [m1456](solved/m1456/README.md) — Ch. 62 Q13 second clause: relationship of genus and dimension | Exact global spectrum for each realized genus in R³: [0,3] for genus zero, [1,3] for positive genus, including infinite genus. [Written proof and audited dimension kernel](solved/m1452/README.md). |

### [Recovering numerical compactness bounds from finite vector tests](PROOF-TOOLS.md#recovering-numerical-compactness-bounds-from-finite-vector-tests)

| Problem | Result |
|---|---|
| [m1198](solved/m1198/README.md) | Ch. 53 Problem 7(l). Internal cardinal invariant for locally convex spaces: finite-vector tests on pointwise bounded, pointwise closed families of continuous linear forms recover compact tightness. |
| [m1199](solved/m1199/README.md) | Ch. 53 Problem 8(w). The same intrinsic finite-vector-test invariant works for weak linear topological spaces. |

### [Factoring a continuous linear functional through finitely many evaluations](PROOF-TOOLS.md#factoring-a-continuous-linear-functional-through-finitely-many-evaluations)

| Problem | Result |
|---|---|
| [m1201](solved/m1201/README.md) | Ch. 53 Problem 9(l). Intrinsic locally convex linear criterion via countable compact sequential dual layers. Tkachuk (1985) credited; written dual reconstruction and four sequential-space Mathlib lemmas audited 49416615122. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416615122). |
| [m1202](solved/m1202/README.md) | Ch. 53 Problem 9(w). Intrinsic weak linear criterion via countable compact sequential dual layers. Tkachuk (1985) credited; written dual reconstruction and four sequential-space Mathlib lemmas audited 49416615122. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416615122). |

### [Controlling oscillation from interval endpoints](PROOF-TOOLS.md#controlling-oscillation-from-interval-endpoints)

| Problem | Result |
|---|---|
| [m1216](solved/m1216/README.md) — Ch. 55 Problem 1 | Negative: metacompact Cp([0,omega1]) is not Lindelof. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written credited reconstruction. |
| [m1218](solved/m1218/README.md) — Ch. 55 Problem 3 | Negative: the same function space is not realcompact, via countable-coordinate dependence. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written credited reconstruction. |
| [m1219](solved/m1219/README.md) — Ch. 55 Problem 4 | Negative: metacompact Cp([0,omega1]) with domain of uncountable tightness. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written credited reconstruction. |
| [m1226](solved/m1226/README.md) — Ch. 55 Problem 11 | Negative even for a compact domain: ordinal Cp is metacompact, not Lindelof. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written credited reconstruction. |
| [m1227](solved/m1227/README.md) — Ch. 55 Problem 12 | Negative even for a compact domain: the ordinal has uncountable tightness. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written credited reconstruction. |
| [m1233](solved/m1233/README.md) — Ch. 55 Problem 18 | Affirmative: finite endpoint recovery upgrades sigma-metacompactness of Cp([0,omega1]) to metacompactness. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written credited reconstruction. |
| [m1235](solved/m1235/README.md) — Ch. 55 Problem 20 | Affirmative: the ordinal embeds by identity into a space with metacompact Cp. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written credited reconstruction. |

### [Keeping only sensitive coordinates](PROOF-TOOLS.md#keeping-only-sensitive-coordinates)

| Problem | Result |
|---|---|
| [m1225](solved/m1225/README.md) — Ch. 55 Problem 10 | Affirmative in ZFC: every Tychonoff space embeds in a dyadic cube whose Cp is metacompact. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49417063475); written proof. |
| [m1228](solved/m1228/README.md) — Ch. 55 Problem 13 | Negative in ZFC: a dyadic cube contains a closed copy of beta(omega_1 discrete), whose Cp is not metacompact by Dow–Junnila–Pelant (1997). [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49417063475); written proof. |
| [m1232](solved/m1232/README.md) — Ch. 55 Problem 17 | Negative in ZFC: the nonmetrizable Cantor cube 2^omega_1 has metacompact Cp. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49417063475); written proof. |

### [Preserving a finite cover under perturbation and measuring distance to a prefix](PROOF-TOOLS.md#preserving-a-finite-cover-under-perturbation-and-measuring-distance-to-a-prefix)

| Problem | Result |
|---|---|
| [m1301](solved/m1301/README.md) — Ch. 56 Q9.3 | Exact Borel rank: D_n={dim X≤n} in GH is G_delta but not F_sigma for every finite n≥0. Written finite-cover stability and Baire proof; shared Lean metric audit 49429763261. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49429763261). |
| [m1310](solved/m1310/README.md) — Ch. 56 Q9.12 | Negative to a universal Borel-type classification: for every n≥1 an explicit Polish space has a non-Borel dimension≥n family in its Wijsman hyperspace, via continuous ill-founded-tree reduction. Pol–Pol (2018) and Debs–Saint Raymond credited; written proof and shared metric audit 49429763261. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49429763261). |

### [Using compact uniform control and countable oscillation regions](PROOF-TOOLS.md#using-compact-uniform-control-and-countable-oscillation-regions)

| Problem | Result |
|---|---|
| [m1463](solved/m1463/README.md) — Ch. 63 Q1.5, compact × second-countable zero-set universal | Affirmative in ZFC: compact uniform slices and countably many open oscillation regions give a sigma-locally finite base. Three Lean kernels and one focused independent detector replay (49166130578). [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166130578). |
| [m1464](solved/m1464/README.md) — Ch. 63 Q1.6, Lindelöf–Sigma zero-set universals | Exact intrinsic iff criterion using a countable family of local oscillation tests on bounded continuous functions; reconstruct a closed subspace of a compact cube times a second-countable index space. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49167430213). |

### [Using chromatic number and parity to control edge composition](PROOF-TOOLS.md#using-chromatic-number-and-parity-to-control-edge-composition)

| Problem | Result |
|---|---|
| [m1499](solved/m1499/README.md) — Ch. 64 Q4 | Negative in ZFC on a countable set: high-girth chromatic graph edges force a strictly finer nondiscrete join for a maximal preorder-omitting quasi-uniformity. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49424039280); complete written proof. |
| [m1500](solved/m1500/README.md) — Ch. 64 Q5 | Negative in ZFC: short even walks force a strictly finer uniformity below the infimum of all quasi-uniform anti-atoms; the interval has only uniformities. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49424039280); complete written proof. |

### [Realizing each binary sequence inside a compact fiber](PROOF-TOOLS.md#realizing-each-binary-sequence-inside-a-compact-fiber)

| Problem | Result |
|---|---|
| [m1510](solved/m1510/README.md) — Ch. 65 Problem 3.1 | Affirmative in ZFC: finite binary observation recovery in compact fibres gives a continuous surjective factor over the interval. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637); Gutev–Valov (2009) credited. |
| [m1511](solved/m1511/README.md) — Ch. 65 Problem 3.2 | Affirmative in ZFC: a uniformly convergent binary series gives a continuous function surjective on every compact perfect fibre. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637); Gutev–Valov (2009) credited. |

### [Recovering bounded-exponent groups from cardinal rank tables](PROOF-TOOLS.md#recovering-bounded-exponent-groups-from-cardinal-rank-tables)

| Problem | Result |
|---|---|
| [m864](solved/m864/README.md) — Ch. 40 Problem 5.6(a) | Sufficient conditions in ZFC: one group is compact abelian of finite exponent and its cardinal rank table is uniquely recoverable from the abstract ranks and the weight; this includes the metrizable case. Also, a strongly complete profinite group has the required rigidity, including nonabelian examples by Nikolov–Segal. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49476702709). |
| [m865](solved/m865/README.md) — Ch. 40 Problem 5.6(b) | Sufficient conditions in ZFC: compact metrizable abelian groups of finite exponent; exact rigidity criterion throughout the compact bounded-exponent class by algebraic rank table and maximum weight, with a cardinal-collision obstruction. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49476702709). |

### [Recovering character topologies through annihilators and restricted kernels](PROOF-TOOLS.md#recovering-character-topologies-through-annihilators-and-restricted-kernels)

| Problem | Result |
|---|---|
| [m839](solved/m839/README.md) — Ch. 40 Problem 2.1 (TB) | Exact algebraic characterization of Hausdorff totally bounded group topologizability by separating normalized positive-definite difference kernels of finite Gram rank (equivalently finite-rank positive forms on the complex group algebra). [Written proof](research/ProofToolsCommon/ROUND-9.md). |
| [m844](solved/m844/README.md) — Ch. 40 Problem 2.2 (ATB) | Every abstract Abelian group admits a Hausdorff totally bounded group topology. Explicit cyclic-character extension and evaluation embedding; the book's Discussion 2.3(a) and the classical divisible-group theorem are credited. [Written proof](research/ProofToolsCommon/ROUND-3.md). |
| [m846](solved/m846/README.md) — Ch. 40 Problem 3.2 (AC) | Exact ZFC criterion: every homomorphism A → T is evaluation at an element of G. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540). |
| [m847](solved/m847/README.md) — Ch. 40 Problem 3.2 (AΩ) | Exact ZFC criterion: for each countable D≤G, every homomorphism A/B_D → T is an evaluation, where B_D annihilates D. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540). |
| [m848](solved/m848/README.md) — Ch. 40 Problem 3.2 (ACC) | Exact criterion: every injective sequence admits one free ultrafilter whose simultaneous character limits are evaluation at a point of G. Classical ultrafilter and Comfort–Ross inputs credited. [Written proof](research/ProofToolsCommon/ROUND-3.md). |
| [m858](solved/m858/README.md) — Ch. 40 Question 5.1 | Negative in ZFC: a common free ultrafilter would preserve countable compactness in every product, contradicting the 2021 ZFC two-group counterexample of Hrusak–van Mill–Ramos-Garcia–Shelah. [Written proof](research/ProofToolsCommon/ROUND-6.md). |
| [m849](solved/m849/README.md) — Ch. 40 Problem 3.2 (AP) | Exact ZFC criterion: every homomorphism B → T on a countable subgroup B≤A is the restriction of an evaluation. Published h-embeddedness criterion credited; explicit cylinder recovery. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540). |
| [m851](solved/m851/README.md) — Ch. 40 Problem 3.4 | Exact ZFC criterion: A and B belong to the same orbit under the pullback action of Aut(G). [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540). |
| [m868](solved/m868/README.md) — Ch. 40 Problem 5.9 | Exact ZFC criterion: every kernel B with A/B nonzero cyclic of prime-power order or a Prüfer p-group is realized as an evaluation kernel. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540). |

### [Recovering uniform witnesses from conjugation-invariant neighborhoods](PROOF-TOOLS.md#recovering-uniform-witnesses-from-conjugation-invariant-neighborhoods)

| Problem | Result |
|---|---|
| [m811](solved/m811/README.md) — Ch. 38 Q5 | Yes: boundedness is unnecessary for an FSIN group to be SIN. Credited 2026 preprint transfer. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941). |
| [m814](solved/m814/README.md) — Ch. 38 Q7 | Yes: left uniformly discrete subsets of FSIN groups are right uniformly discrete. Credited 2026 preprint transfer. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941). |
| [m816](solved/m816/README.md) — Ch. 38 Q9 | Yes: the extra precompactness hypothesis is unnecessary for FSIN implies SIN. Credited 2026 preprint transfer. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941). |
| [m817](solved/m817/README.md) — Ch. 38 Q10 | Yes: every FSIN group embeds into a product of metrizable groups, even SIN factors. Credited 2026 preprint transfer. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941). |
| [m818](solved/m818/README.md) — Ch. 38 Q11 | Yes: the assumed product embedding is unnecessary for FSIN implies SIN. Credited 2026 preprint transfer. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941). |

### [Recovering atomic supports and separating tail patterns](PROOF-TOOLS.md#recovering-atomic-supports-and-separating-tail-patterns)

| Problem | Result |
|---|---|
| [m966](solved/m966/README.md) — Ch. 43 Q2.5 | Negative in ZFC: recover coordinate atoms from a quartic identity and distinguish two weak-null sphere sequences by an invariant observer. Alternative proof; Pestov, Ibarlucía–Megrelishvili and Topology by Example credited. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358). |
| [m972](solved/m972/README.md) — Ch. 43 Q3.5 | Negative for both actions, for every stated exponent: tail transpositions defeat equivariant normality; Banach–Lamperti and earlier direct Hilbert/ℓ⁴ proofs credited. [Shared scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358). |

### [Calibrating and completing free groups with two-letter differences](PROOF-TOOLS.md#calibrating-and-completing-free-groups-with-two-letter-differences)

| Problem | Result | Verification |
|---|---|---|
| [m1545](solved/m1545/README.md) — Ch. 66 Q1.18 | Complete possible-spectrum classification for ordinary completed Graev metrics: the full nonnegative ray or an additive submonoid with zero isolated. Uses the book's finite-stage spectrum fact; calibrated small-pair argument also works for free abelian groups. | [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49583756998) |
| [m1546](solved/m1546/README.md) — Ch. 66 Q1.19 | Explicit summable conjugated-pair codes for free and free abelian Graev completions, with finite matching distance estimates, equality criterion, product, and inverse; no unique normal form claimed. | [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49583756998) |

### [Recovering free-group retractions by pair cancellation and parity](PROOF-TOOLS.md#recovering-free-group-retractions-by-pair-cancellation-and-parity)

| Problem | Result |
|---|---|
| [m1552](solved/m1552/README.md) — Ch. 66 Q2.2 | Affirmative in ZFC: the assumed Mal'tsev homomorphism forces five-variable heap associativity; choosing a basepoint recovers a group on X. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880). |
| [m1555](solved/m1555/README.md) — Ch. 66 Q2.6 | Affirmative in ZFC: a one-bit semidirect product implements the alternating-sign retraction continuously on all odd words. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880). |
| [m1556](solved/m1556/README.md) — Ch. 66 Q2.7 | Affirmative in ZFC for all three clauses: translation recovers a subgroup from an M-closed set; the parity retraction transfers M-retrality to ordinary retrality. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880). |
| [m1557](solved/m1557/README.md) — Ch. 66 Q2.8 | Affirmative in ZFC: discrete branch-cut homomorphisms control the canonical retraction at arbitrary word lengths; also follows from m1558 and the classical Boolean retraction. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880). |
| [m1558](solved/m1558/README.md) — Ch. 66 Q2.9 | Affirmative for every n in ZFC: prefix-suffix parity cancellation and a finite ordered quotient of the selected branch establish equality of the two specified retractions at all odd lengths. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880). |
| [m1562](solved/m1562/README.md) — Ch. 66 Q2.14 | Necessary-and-sufficient finite-configuration characterization of Abelian and Boolean retracts using symmetry, cancellation and local pair budgets. For compact spaces the budget is replaced by continuity at each finite arity. [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49592476683). |

### [Recovering hyperspace fixed points from small tree retractions](PROOF-TOOLS.md#recovering-hyperspace-fixed-points-from-small-tree-retractions)

| Problem | Result |
|---|---|
| [m688](solved/m688/README.md) — Ch. 35 Problem 1 | Affirmative: Cauty's internal tree retraction with displacement less than epsilon/3 has every fibre of diameter at most 2epsilon/3. Complete credited deduction translating the two epsilon-retraction definitions. [Written proof](research/ProofToolsCommon/ROUND-8.md). |
| [m717](solved/m717/README.md) | Ch. 35 Problem 27(a). Affirmative: small tree retractions recover fixed points in C(X). |
| [m718](solved/m718/README.md) | Ch. 35 Problem 27(b). Affirmative: small tree retractions recover fixed points in 2^X. |
| [m719](solved/m719/README.md) | Ch. 35 Problem 27(c). Affirmative for every n≥1: small tree retractions recover fixed points in F_n(X). |


### [Recovering rooted arc selections and contractions by a scalar height](PROOF-TOOLS.md#recovering-rooted-arc-selections-and-contractions-by-a-scalar-height)

| Problem | Result |
|---|---|
| [m733](solved/m733/README.md) | Ch. 35 Problem 39(a). Negative: scalar height gives a rigid continuous selection on the credited smooth dendroid without a mean. |
| [m734](solved/m734/README.md) | Ch. 35 Problem 39(b). Negative: scalar height contracts every subcontinuum of the credited smooth dendroid without a mean. |


### [Transporting compact closure through a map](PROOF-TOOLS.md#transporting-compact-closure-through-a-map)

| Problem | Result |
|---|---|
| [P1012](solved/P1012/README.md) — WAC does not imply AC | A countably compact ordinal counterexample |
| [m854](solved/m854/README.md) — Ch. 40 Problem 4.2(a) | Sufficient condition for all Omega, CC and TB: pull back the countable-support subgroup of an uncountable product along an open continuous epimorphism; the resulting proper dense subgroup is countably closed. No compact-kernel assumption. [Written proof](research/ProofToolsCommon/ROUND-4.md). |
| [m855](solved/m855/README.md) — Ch. 40 Problem 4.2(b) | A proper dense countably closed finite-index normal subgroup gives strict refinements preserving Omega, CC and TB; explicit ZFC constant-tail examples, even nonabelian. [Written proof](research/ProofToolsCommon/ROUND-5.md). |
| [m856](solved/m856/README.md) — Ch. 40 Problem 4.3(a) | Intermediate groups strictly containing a countable-support subgroup of a compact product have proper dense witnesses in Omega, CC, P and TB; compact target impossible. [Written proof](research/ProofToolsCommon/ROUND-5.md). |
| [m857](solved/m857/README.md) — Ch. 40 Problem 4.3(b) | Exact graph tests for compact-like refinements, necessary source-class obstruction and explicit sufficient constant-tail factor conditions for Omega, CC, P and TB. Compact strict refinement impossible. [Written proof](research/ProofToolsCommon/ROUND-5.md). |

### [Preserving uniform displacement by finite distance profiles](PROOF-TOOLS.md#preserving-uniform-displacement-by-finite-distance-profiles)

| Problem | Result |
|---|---|
| [m1007](solved/m1007/README.md) — Ch. 44 Q9 | Affirmative in ZFC: arbitrarily small nonidentity involutions of the Urysohn sphere give a nondiscrete uniform topology. [Written proof](research/ProofToolsCommon/ROUND-14.md). |
| [m1008](solved/m1008/README.md) — Ch. 44 Q10 | Negative in ZFC (written proof): arbitrarily small uniform isometries of the Urysohn sphere have no m-th root for any integer m>=2, by a bounded-displacement orbit amalgam preserving an intrinsically recognizable integer shift. [Written proof](research/ProofToolsCommon/ROUND-15.md). |
| [m1009](solved/m1009/README.md) — Ch. 44 Q11 | Negative in ZFC: every uniform identity neighborhood contains a nontrivial two-element subgroup, by extending distance profiles without increasing displacement. [Written proof](research/ProofToolsCommon/ROUND-14.md). |
| [m1010](solved/m1010/README.md) — Ch. 44 Q12 | Negative in ZFC: the uniform isometry group has arbitrarily small nontrivial subgroups, whereas Banach–Lie groups have the no-small-subgroups property. [Written proof](research/ProofToolsCommon/ROUND-14.md). |

### Tools with one indexed application


| Problem | Result | Proof tool |
|---|---|---|
| [m1028](solved/m1028/README.md) — Ch. 44 Q30 | Explicit arithmetic model on the natural numbers for the universal ultrahomogeneous metric with distances 0,1,2,3: a base-four digit test with recursion only on logarithmically smaller labels. Complete finite-type extension proof; credited classical background. [Written proof](research/ProofToolsCommon/ROUND-15B.md). | [Computing universal discrete distances from numerical codes](PROOF-TOOLS.md#computing-universal-discrete-distances-from-numerical-codes) |
| [m979](solved/m979/README.md) — Ch. 43 Q5.2 | Negative in ZFC: a two-letter scalar difference detects a discontinuous induced action on the ordinary free group; counterexamples for every non-locally compact metrizable acting group. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49580673413). | [Detecting free-group obstructions with scalar differences](PROOF-TOOLS.md#detecting-free-group-obstructions-with-scalar-differences) |
| [m992](solved/m992/README.md) — Ch. 43 Q6.16 | Affirmative in ZFC, even Asplund-trivial: lift double coordinate swaps to circle actions, kill a bilateral block shift, recover arbitrary block maps by one commutator, and approximate arbitrary Hilbert-cube homeomorphisms. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49481527811). | [Recovering arbitrary block actions from a killed bilateral shift](PROOF-TOOLS.md#recovering-arbitrary-block-actions-from-a-killed-bilateral-shift) |
| [m995](solved/m995/README.md) — Ch. 43 Q7.5 | Negative in ZFC, even for a faithful two-element group action: equivariant transfer of the Avilés–Koszmider non-RN image. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49479983533). | [Adding a faithful finite action to an obstruction](PROOF-TOOLS.md#adding-a-faithful-finite-action-to-an-obstruction) |
| [m998](solved/m998/README.md) — Ch. 43 Q7.8 | Affirmative by countable reflection, a separated multiplication grid and binary recovery in an Asplund dual; uses the reconstructed Peng–Xie–Yang 2026 theorem. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49479983533). | [Recovering binary patterns from separated product grids](PROOF-TOOLS.md#recovering-binary-patterns-from-separated-product-grids) |
| [P22](solved/P22/README.md) | Equivalent to the existence of a Souslin tree. Project reconstruction of the published argument credited to Gruenhage. | [Using minimal rectangles in a tree-like basis](PROOF-TOOLS.md#using-minimal-rectangles-in-a-tree-like-basis) |
| [P23](solved/P23/README.md) — irrational Sorgenfrey line | Affirmative in ZFC; ranked split-interval Scott domain. Endpoint-retention core verified in Lean; complete topological construction written. | [Retaining an endpoint of a nested interval](PROOF-TOOLS.md#retaining-an-endpoint-of-a-nested-interval) |
| [P26](solved/P26/README.md) — heredity of weak perfection in GO-spaces | Affirmative in ZFC, even for GO-subspaces of weakly perfect T₁ spaces | [Repairing dense tests in a convex basis](PROOF-TOOLS.md#repairing-dense-tests-in-a-convex-basis) |
| [P28](solved/P28/README.md) — branch orders excluding a copy in each node | ZFC classification by countably many monotone quotients with closed joint image. [Lean reconstruction](solved/P28/Quotients.lean#L475) | [Recovering an ordered branch space from scalar coordinates](PROOF-TOOLS.md#recovering-an-ordered-branch-space-from-scalar-coordinates) |
| [P29](solved/P29/README.md) — representation by countable trees | ZFC characterization: removing a countable subset leaves a Gδ subset of ℝ | [Removing countable boundary exceptions in an order](PROOF-TOOLS.md#removing-countable-boundary-exceptions-in-an-order) |
| [P31 — Aronszajn trees](solved/P31/README.md) | A Souslin subtree obtained by pruning to cones with interior | [Pruning tree cones that have empty interior](PROOF-TOOLS.md#pruning-tree-cones-that-have-empty-interior) |
| [P49 — restricted Niemytzki planes](solved/P49/README.md) | ZFC characterization: property (a) iff the boundary subset of the real line is a Δ-set. Both directions proved; tangent-score bridge verified in Lean. | [Measuring membership in a tangent disk](PROOF-TOOLS.md#measuring-membership-in-a-tangent-disk) |
| [P65–P67](solved/P65-P67/README.md) | Negative via a common target ℕ ⊔ S and a target-retract proof using a published base counterexample. | [Restricting a function-space argument to a retract of the target](PROOF-TOOLS.md#restricting-a-function-space-argument-to-a-retract-of-the-target) |
| [P68 — universal concordance detector](solved/P68/README.md) | Negative in ZFC: any fixed family of targets admits one simultaneous harmonic domain that fails self-concordance. [`familyCounterexample`](solved/P68/Detector.lean#L358). | [Transporting a known obstruction along a fixed source map](PROOF-TOOLS.md#transporting-a-known-obstruction-along-a-fixed-source-map) |
| [P82](solved/P82-P83/P82-ESSENTIAL.md) — compact-covering s-images | Affirmative in ZFC via essential finite neighborhood covers. | [Replacing an open cover by finitely many essential fiber neighborhoods](PROOF-TOOLS.md#replacing-an-open-cover-by-finitely-many-essential-fiber-neighborhoods) |
| [Ch. 49, Question 5.3 (p. 513): incomplete prototype information](solved/Ch49-Q5.3/README.md) | Complete reformulation of (iii): exact observable fidelity, persistence of possible types and of one reconstruction rule; sharp fixed-data characterization for compact prototypes, constructive regimes and impossibility results. Not universal reconstruction. | [Keeping every prototype compatible with the data](PROOF-TOOLS.md#keeping-every-prototype-compatible-with-the-data) |
| [Ch. 49, Question 5.5 (p. 514): algorithm stability](solved/Ch49-Q5.5/README.md) | Joint data/tolerance stability, exact failure radius, branch-complete margin certificates and effective tests for finite semialgebraic traces; adaptive interval-mesh reconstruction with sharp radius 1/40 and persistent stability. | [Bounding instability by the distance to the failure set](PROOF-TOOLS.md#bounding-instability-by-the-distance-to-the-failure-set) |
| [P1011](solved/P1011/README.md) — compact inverse semigroups | (a) no; [(b)](solved/P1011/P1011b.md) yes, without assuming Lawson or metrizability of the maximal groups; [(c)](solved/P1011/P1011c-hereditary.md) no, even in the hereditary variant; [(d)](solved/P1011/P1011d.md) no for all six classes | [Counting disjoint open sets with a finite Haar bound](PROOF-TOOLS.md#counting-disjoint-open-sets-with-a-finite-haar-bound) |
| [m117](solved/m117/README.md) — Ch. 5 Q9, countable-product C-embedding | Affirmative: dominated finite-coordinate approximations and uniform correction. [Audited Lean kernel](solved/m117/WeightedCylinder.lean) · [axioms](solved/m117/axioms.txt). | [Choosing a continuous truncation depth](PROOF-TOOLS.md#choosing-a-continuous-truncation-depth) |
| [m129](solved/m129/README.md) — Ch. 6 Q1, double-arrow square | Affirmative in ZFC: exact rank 4, and finite powers have exact rank 2^r; [audited generic-fibre proof](solved/m129/GenericFibres.lean). | [Recovering all points of a fiber from its approach directions](PROOF-TOOLS.md#recovering-all-points-of-a-fiber-from-its-approach-directions) |
| [m130](solved/m130/README.md) — Ch. 6 Q2, ordered square rank | Negative in ZFC: a compact LOTS of exact rank 3 has square in LΣ(≤7), not LΣ(9). [Lean kernel](solved/m130/GraphCarriers.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49159659705). | [Covering an uncountable square by countably many partial graphs](PROOF-TOOLS.md#covering-an-uncountable-square-by-countably-many-partial-graphs) |
| [m144](solved/m144/README.md) — Ch. 6 Q16, absoluteness of compact LΣ(<ω) | Affirmative in ZFC (upward Wallman interpretation), by well-founded finite-core witness trees. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49162823217). | [Using a well-founded tree of finite core witnesses](PROOF-TOOLS.md#using-a-well-founded-tree-of-finite-core-witnesses) |
| [m172](solved/m172/README.md) — Ch. 7 Q23, countable case | Negative in ZFC; Lipin's crossing-fibre rank construction, reconstructed and [four Lean kernels audited](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49236974748). | [Coloring a product by parent rank](PROOF-TOOLS.md#coloring-a-product-by-parent-rank) |
| [m295](solved/m295/README.md) | Ch. 9 Q10.4. Yes under CH. Prefix coding retains a closed non-Menger rectangle in an unbounded strong measure zero group. | [Retaining a product obstruction inside a thin coded set](PROOF-TOOLS.md#retaining-a-product-obstruction-inside-a-thin-coded-set) |
| [m581](solved/m581/README.md) | Ch. 32 Problem 10. Affirmative in ZFC: the arc is the only finite graph with F_3(G) a product of two nondegenerate continua. Low-dimensional factor recognition and the multiplicative obstruction from intrinsic regular-component germs; Castañeda–Illanes, Kosiński, Rosicki and Bott credited. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49384792260). | [Detecting a Cartesian factor with local homology](PROOF-TOOLS.md#detecting-a-cartesian-factor-with-local-homology) |
| [m605](solved/m605/README.md) | Ch. 32 Problem 34. Negative in ZFC: every lambda-dendroid has unicoherent finite symmetric products. Reconstruct finite-set inverse limits and recover intersections without surjectivity of the restricted intersection maps. Cook and Castañeda-Alvarado–Sánchez-Martínez credited. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49370138247). | [Reconstructing finite subsets from inverse-limit coordinates](PROOF-TOOLS.md#reconstructing-finite-subsets-from-inverse-limit-coordinates) |
| [m637](solved/m637/README.md) | Ch. 33 Problem 13. Under the stated conjugacy hypothesis, a countable pruned tree of rational PL homeomorphisms constructs a convergent conjugacy sequence (non-effective transfinite selection); the skew tent example disproves piecewise differentiability. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49357490345). | [Using a pruned tree of approximate conjugacies](PROOF-TOOLS.md#using-a-pruned-tree-of-approximate-conjugacies) |
| [m664](solved/m664/README.md) | Ch. 34 Question 18. Negative for powers n≥2: reconstruct Illanes's counterexample by successive synchronized light pullbacks and Hausdorff recovery. [Shared local audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49396517289); complete written topology, external review invited. | [Recovering limits from synchronized light pullbacks](PROOF-TOOLS.md#recovering-limits-from-synchronized-light-pullbacks) |
| [m1042](solved/m1042/README.md) — Ch. 44 Q42(a) | Negative in ZFC: explicit commuting left-right actions of BS(2,3) give a four-word-test neighborhood with no relatively compact approximation. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210096630). | [Detecting an element invisible to all finite quotients](PROOF-TOOLS.md#detecting-an-element-invisible-to-all-finite-quotients) |
| [m1056](solved/m1056/README.md) | Ch. 46 Q3. Affirmative in ZFC: finite Cartesian products of canonical Sturmian cut-and-project tilings give quasiperiodic hulls of explicit polyhedral shape (S¹∨S¹)^d, metrically equivalent to toral Kronecker actions. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49213069006). | [Recovering products of tiling systems from independent coordinates](PROOF-TOOLS.md#recovering-products-of-tiling-systems-from-independent-coordinates) |
| [m618](solved/m618/README.md) | Ch. 32 Problem 47. Affirmative in ZFC, even for n≥2: small disjoint obstacles cannot block opposite product faces; recover an avoiding continuum neighborhood and transport it through the finite-fibre symmetric quotient. Illanes–Martínez-Montejano (2011) credited. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49373334361). | [Recovering ordered interval crossings from disjoint clopen patches](PROOF-TOOLS.md#recovering-ordered-interval-crossings-from-disjoint-clopen-patches) |
| [m721](solved/m721/README.md) | Ch. 35 Problem 29. Kelley is equivalent to one-sided approximation of individual arcs with perturbed endpoints. | [Recovering Kelley approximation one arc at a time](PROOF-TOOLS.md#recovering-kelley-approximation-one-arc-at-a-time) |
| [m771](solved/m771/README.md) | Ch. 36 Problem 5.9. A totally disconnected transverse image and a line-embeddable fiber exclude singleton disk interiors. | [Ruling out a two-dimensional patch by a transverse coordinate](PROOF-TOOLS.md#ruling-out-a-two-dimensional-patch-by-a-transverse-coordinate) |
| [m826](solved/m826/README.md) — Ch. 39 Problem 6 | Exact characterization of all targets via a single canonical finite-convergence forest and a set-sized fixed-point deletion test. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49418605765); complete written proof. | [Building one finite-depth forest of convergence witnesses](PROOF-TOOLS.md#building-one-finite-depth-forest-of-convergence-witnesses) |
| [m834](solved/m834/README.md) — Ch. 39 Q14 | Exact effective-descent criterion in Unif by simultaneous lifting of two adjacent entourage edges. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413638524); complete written uniformity and categorical argument. | [Coding incidence types and keeping a shared middle point](PROOF-TOOLS.md#coding-incidence-types-and-keeping-a-shared-middle-point) |
| [m1061](solved/m1061/README.md) | Ch. 46 Q8. Linear equivalence iff two-sided finite orbit-distance tests with coverage succeed at all scales. | [Recovering tiling equivalence from two-sided distance tests](PROOF-TOOLS.md#recovering-tiling-equivalence-from-two-sided-distance-tests) |
| [m1069](solved/m1069/README.md) | Ch. 46 Q16. A translation-graded quiver algebra recovers continuous eigenvalues by homogeneous commutation. | [Reading dynamical eigenvalues from translation commutation](PROOF-TOOLS.md#reading-dynamical-eigenvalues-from-translation-commutation) |
| [m1161](solved/m1161/README.md) | Ch. 52 Q11. No for infinite algebras. Continuum many independent elements with infinitely many prescribed antichain witnesses per pattern. | [Keeping all finite Boolean patterns independent](PROOF-TOOLS.md#keeping-all-finite-boolean-patterns-independent) |
| [m1349](solved/m1349/README.md) — Ch. 58 Q10 | Negative in ZFC: Bing–Michael's zero-dimensional normal metacompact space fails property C; explicit reconstruction by finite-support observers and compatible Delta-system patterns. Bing, Michael and TBE-OP-2915 credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440815560); written proof. | [Making each coordinate test see finitely many points](PROOF-TOOLS.md#making-each-coordinate-test-see-finitely-many-points) |
| [m1428](solved/m1428/README.md) — Ch. 60 Q5.7: multiplicative τ-normal functors | Exactly power functors with index size ≤τ; equality at actual uncountable weight; literal upper-bound reading negative. Credited Boolean-algebra recovery; [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49450225742). | [Recovering a compact-space functor from two-point tests](PROOF-TOOLS.md#recovering-a-compact-space-functor-from-two-point-tests) |
| [m1429](solved/m1429/README.md) — Ch. 60 Q5.8 | Affirmative counterpart of Shchepin's spectral theorem for generalized normal functors, with standard continuous surjective spectra, completeness and weight bounds; one Hilbert-cube probe removes bicommutativity. Classical spectral antecedent credited. [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49455942066). | [Testing kernel inclusion on the Hilbert cube and marking tuples](PROOF-TOOLS.md#testing-kernel-inclusion-on-the-hilbert-cube-and-marking-tuples) |
| [m1229](solved/m1229/README.md) — Ch. 55 Problem 14 | Affirmative for compact and even pseudocompact domains via classical F_sigma heredity. [Lean cover audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49419965166); function-space application written. | [Getting a point-finite refinement from increasing closed sets](PROOF-TOOLS.md#getting-a-point-finite-refinement-from-increasing-closed-sets) |
| [m1234](solved/m1234/README.md) — Ch. 55 Problem 19 | Affirmative: dense hereditarily metacompact rational coefficient span for every compact ordinal interval; TBE-OP-2719 credited. [Lean rank audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413984580). | [Ranking finite coefficient lists](PROOF-TOOLS.md#ranking-finite-coefficient-lists) |
| [m1476](solved/m1476/README.md) — Ch. 63 Q2.6, restricted families of representatives on the real line | Affirmative geometric answer in ZFC: a fixed Hausdorff-dimension-zero Cantor carrier plus one interval preserves the entire embeddability quotient; Borel-only representations are impossible in general. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49168756461). | [Keeping embeddability under a change of carrier](PROOF-TOOLS.md#keeping-embeddability-under-a-change-of-carrier) |
| [m1497](solved/m1497/README.md) — Ch. 64 Q2 | Nontransitive anti-atoms exist in ZFC on every infinite set: unique short directed paths and subpolynomial rank partitions force every transitive refinement of a nondiscrete quasi-uniformity to be discrete. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49426059435); complete written proof. | [Separating bounded-length paths by rank or first difference](PROOF-TOOLS.md#separating-bounded-length-paths-by-rank-or-first-difference) |
| [m1498](solved/m1498/README.md) — Ch. 64 Q3 | Intrinsic criterion for infima of quasi-uniform anti-atoms by joint Stone edge closure and minimal point hulls; subsequent counterexamples m1499/m1500 show failure even for uniformities. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49422319650); complete written proof. | [Composing adjacent edges in a Stone space](PROOF-TOOLS.md#composing-adjacent-edges-in-a-stone-space) |
| [m1542](solved/m1542/README.md) — Ch. 66 Q1.15 | Affirmative in ZFC: rectangular cofinal accumulation recovers pseudocompactness of the mixed product, then the Stone–Čech dimension inequality applies. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49195162662); credited classical inputs. | [Recovering pseudocompactness from common rectangular hits](PROOF-TOOLS.md#recovering-pseudocompactness-from-common-rectangular-hits) |
| [m1560](solved/m1560/README.md) — Ch. 66 Q2.12 | Negative in ZFC for compact spaces, metrizable compacta and manifolds: odd-sphere stereographic translation and comparison of two distances produce a separately continuous Mal'tsev operation on S^5, whereas Adams's H-space obstruction excludes every jointly continuous one. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49614866615). | [Selecting pointed transport by comparing two distances](PROOF-TOOLS.md#selecting-pointed-transport-by-comparing-two-distances) |
| [m1567](solved/m1567/README.md) — Ch. 66 Q4.2 | Affirmative in ZFC: finite and countable productivity and multiplication by Polish spaces using the same Polish-domain characterization. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49311578608). | [Using a weighted product metric](PROOF-TOOLS.md#using-a-weighted-product-metric) |
| [m1570](solved/m1570/README.md) — Ch. 66 Q5.3 | Necessary-and-sufficient tests for realizability as greatest, minimal or least equivariant compactification: the canonical group Homeo(K;X) eliminates all acting-group choices, and scalar oscillation and single-pair invariant equivalence saturation give explicit tests. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49617573363). | [Recovering extremal compactifications from their canonical action](PROOF-TOOLS.md#recovering-extremal-compactifications-from-their-canonical-action) |
| [m1583](solved/m1583/README.md) | Exact compact-lift characterization by sequence neighborhoods, via a compact remainder argument and the universal sum of convergent sequences. | [Pulling a sequence neighborhood back to a compact carrier](PROOF-TOOLS.md#pulling-a-sequence-neighborhood-back-to-a-compact-carrier) |
| [m1585](solved/m1585/README.md) — Ch. 68 Q5, connected k-spaces | Negative in ZFC: the countable real product is not sigma-compact; a connected locally compact paracompact source is. [Audited diagonal obstruction](solved/m1585/SigmaObstruction.lean). | [Excluding sigma-compactness by a coordinate diagonal](PROOF-TOOLS.md#excluding-sigma-compactness-by-a-coordinate-diagonal) |
| [m1590](solved/m1590/README.md) — Ch. 68 Q10, strong Sigma-star products | Affirmative in ZFC: vertical interval traces and compact carrier recovery; [Lean kernel](solved/m1590/VerticalTraces.lean). | [Finding a vertical interval retained by a closed network member](PROOF-TOOLS.md#finding-a-vertical-interval-retained-by-a-closed-network-member) |
| [m1591](solved/m1591/README.md) — Ch. 68 Q11, open compact images of aleph-zero spaces | Negative in ZFC: finite-fibre thickening of a binary-tree fan; [Lean kernel](solved/m1591/FiniteFibres.lean). | [Removing thin selections while retaining open images](PROOF-TOOLS.md#removing-thin-selections-while-retaining-open-images) |
| [m1593](solved/m1593/README.md) — Ch. 68 Q13, sigma-CF quasi-bases | Affirmative in ZFC: compact-trace diagonal recovers a sigma-CF open base; [Lean kernel](solved/m1593/TraceDiagonal.lean). | [Flattening two sequential closures by finite traces](PROOF-TOOLS.md#flattening-two-sequential-closures-by-finite-traces) |
| [m1594](solved/m1594/README.md) — Ch. 69 Problem 1 | Sufficient dynamical conditions in ZFC, including genuine saddles: reverse selected commuting flow directions on a common compact trapping neighborhood to recover an asymptotically stable attractor. [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49484100951). | [Recovering polyhedral shape by selective time reversal](PROOF-TOOLS.md#recovering-polyhedral-shape-by-selective-time-reversal) |
| [m1597](solved/m1597/README.md) — fixed point indices | Negative for general periodicity by the project's direct polar-map counterexample and winding-degree computation; full sequence classification credited to Hernández-Corbato–Ruiz del Portal (2015). Written argument. | [Recovering periodicity obstructions from winding numbers](PROOF-TOOLS.md#recovering-periodicity-obstructions-from-winding-numbers) |
| [m1606](solved/m1606/README.md) | Q13. Intrinsic characterization by signed norm matrices and two well-founded trees on dense traces. Written proof with Lean kernel. | [Testing a cover by two kinds of Cauchy sequences](PROOF-TOOLS.md#testing-a-cover-by-two-kinds-of-cauchy-sequences) |

### Case-specific proof steps

These proof links are kept separate where the reuse of a shared tool has not been established.

| Problem | Result | Proof step |
|---|---|---|
| [P24](solved/P24/README.md) | Negative in ZFC by splitting ordinal ladders. Every compact subset is metrizable Gδ, yet there is no base of countable order. | [Splitting an ordinal ladder without splitting compact traces](solved/P24/README.md) |
| [P27 — small diagonal](solved/P27/README.md) | Affirmative by transfer to the order topology | [Transferring the small-diagonal test to the order topology](solved/P27/README.md) |
| [P30](solved/P30/README.md) — Aronszajn lines without Souslin suborders | Affirmative: project CCC vertical-fibre counting obstruction and gamma-to-Lindelöf transfer; Todorčević's published existence theorem and classical incompatibility credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48452236510). | [Counting vertical fibers to exclude Souslin suborders](solved/P30/README.md) |
| [P35 — pseudocompact groups](solved/P35/README.md) | Every Hausdorff pseudocompact group is 2-starcompact | [Transferring pseudocompactness to the product before the star test](solved/P35/README.md) |
| [P70 — sufficient real-function conditions](solved/P70/README.md) | Compact generation gives a sufficient condition for all three real properties asked for. [Proof in Lean](solved/P70/P70Book.lean). | [Using compact generation for the sufficient real-function conditions](solved/P70/README.md) |
| [m167](solved/m167/README.md) | Ch. 7 Q20. Absolute resolvability by two-coloring finite word derivations, with both topology conventions. | [Coloring finite word derivations](solved/m167/README.md) |
| [m188](solved/m188/README.md) | Ch. 8 Q9. Upper Fell hyperspace criterion in every finite power and a countable box obstruction. | [Translating cover tests into the upper Fell hyperspace](solved/m188/README.md) |
| [m229](solved/m229/README.md) | Ch. 9 Q4.2. Yes for the stated uncountable size under MA. A subgroup of size ℵ₁ with the Borel γ-property in all finite powers. | [Meeting finite-power Borel cover requirements under MA](solved/m229/README.md) |
| [m296](solved/m296/README.md) | Ch. 9 Q10.5. Yes consistently. Sparse integer support coding gives Menger without Rothberger in the Weiss model. | [Coding sparse supports by integer sequences](solved/m296/README.md) |
| [m298](solved/m298/README.md) | Ch. 9 Q10.7. Under CH a subgroup of ℤ^ω of size continuum satisfies S₁(BΩ,BΓ) in every finite power by simultaneous integer tests. | [Scheduling simultaneous integer tests in every finite power](solved/m298/README.md) |
| [m300](solved/m300/README.md) | Ch. 9 Q11.2. Independent. Direct fresh-coordinate construction for p < p* and a Fubini ultrafilter proof of the CH side. Machura–Shelah–Tsaban credited. | [Adding fresh coordinates to distinguish refinement relations](solved/m300/README.md) |
| [m349](solved/m349/README.md) — Ch. 15 P5 | Affirmative in ZFC: compact-open real function space on the irrationals is M1. Explicit cylinder escape and closed oscillation cover, Tamano (2008) credited. [Lean audit and detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49314349332). | [Escaping compact tests by a clopen cylinder](solved/m349/README.md) |
| [m375](solved/m370-m384/README.md#m375) — Ch. 17 Q7, least admissible topology | Negative in ZFC: matched-pair reversals and the intersection of one-nonisolated-point refinements exclude a coarsest topology preserving the selection. Hrušák–Martínez-Ruiz (2010), Proposition 3.3, credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). | [Reversing matched pairs to test minimality of a topology](solved/m370-m384/README.md#m375) |
| [m376](solved/m370-m384/README.md#m376) — Ch. 17 Q8, topology determined by every weak selection | Affirmative in ZFC: separated interval components accumulating at zero give a noncompact, disconnected, non-locally-connected example. Finite ray exclusion; Hrušák–Martínez-Ruiz (2010), Example 3.8, credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). | [Isolating interval components with weak selections](solved/m370-m384/README.md#m376) |
| [m384](solved/m370-m384/README.md#m384) — Ch. 17 Q17, compact-hyperspace selection | Affirmative in ZFC: countable clopen separation, a continuous real injection and compact-minimum threshold. Uses the chapter's clopen-separation definition of total disconnectedness. Michael (1951) and Gutev (2007) credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). | [Selecting by a real-coordinate minimum on a compact set](solved/m370-m384/README.md#m384) |
| [m423](solved/m423/README.md) | Affirmative consistently: the project’s metric diagonal selection meets every row in the Hrušák–Ramos-García model. | [Meeting each selection row by metric diagonals](solved/m423/README.md) |
| [m532](solved/m532/README.md) — Ch. 30, Problem 25 | Negative in ZFC: doubling an indecomposable continuum along a closed nowhere dense separator gives a decomposable metric continuum with multiple dense tendril classes. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49191078071); classical continuum inputs credited. | [Doubling a continuum along a closed separator](solved/m532/README.md) |
| [m606](solved/m606/README.md) | Ch. 32 Problem 35. Affirmative in ZFC: a planar neighborhood of X in C(X) yields a 2-cell neighborhood. Reconstruct the published López–Ordoñez argument using strict Whitney levels, sliding-window unions and the planar triod obstruction. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49378433891). | [Sliding across strict Whitney levels](solved/m606/README.md) |
| [m649](solved/m649/README.md) | Ch. 34 Question 3. Affirmative: the nondegenerate homogeneous nonseparating plane continuum is the pseudoarc. Deduction from Hoehn–Oversteegen and the m603–604 monotone-circle obstruction. Written classical deduction; not Lean-formalized. | [Excluding a monotone circle quotient in the plane](solved/m649/README.md) |
| [m1141](solved/m1141/README.md) | Ch. 50 Q8.1. Negative. The Mykhaylyuk–Pol example lifts to two extremally disconnected factors. | [Lifting a counterexample through extremally disconnected factors](solved/m1141/README.md) |
| [m624](solved/m624/README.md) | Ch. 32 Problem 53. Affirmative in ZFC: uncountably many pairwise nonhomeomorphic ray compactifications of any nondegenerate metric continuum, via diagonal ordered excursion budgets. Published answer of Martínez-de-la-Vega and Minc (2014) credited; no priority claim. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49363491749). | [Separating ray compactifications by excursion data](solved/m624/README.md) |
| [m697](solved/m697/README.md) | Ch. 35 P9. Negative in ZFC: the square maps monotonically onto an arc and contains an arc. Sufficient added hypothesis: local connectedness and a surjection onto a dendrite with at most countably many nondegenerate circle-free fibres. Written circle separation proof. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940). | [Testing the lifting claim with a monotone square projection](solved/m697/README.md) |
| [m700](solved/m700/README.md) | Negative in ZFC: finite P(f) is closed, so Li–Ye (1999) gives CR(f)=P(f); the written epsilon-chain argument gives Omega(f)⊂CR(f). Independent transfer. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599). | [Sending a return chain into the chain-recurrent set](solved/m700/README.md) |
| [m1059](solved/m1059/README.md) | Ch. 46 Q6. Negative in ZFC: a marked-block deformation destroys proximality via half-phase drift, even after independent shifts of representatives. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49214816465); complete written counterexample. | [Changing proximality by a marked suspension deformation](solved/m1059/README.md) |
| [m1066](solved/m1066/README.md) | Ch. 46 Q13. Integer near-return criterion for topological weak mixing without FLC. | [Detecting weak mixing with integer near-returns](solved/m1066/README.md) |
| [m1155](solved/m1155/README.md) | Ch. 52 Q7. Grothendieck C(K) characterized by a forbidden pattern of finite lists, closed sets and open sets. | [Testing Grothendieckness through finite lists and closed sets](solved/m1155/README.md) |
| [m1163](solved/m1163/README.md) | Affirmative in ZFC: dense-sample evaluation and operator conjugacy transfer Schlackow’s separable Koszmider compactum to a closed subspace of ℓ∞. | [Conjugating operators through dense evaluation](solved/m1163/README.md) |
| [m1168](solved/m1168/README.md) | Ch. 52 Q18. Yes in ZFC. Simultaneous scalar recovery and a common c₀ carrier on weak-operator separable families. | [Recovering scalar values on a common c₀ carrier](solved/m1168/README.md) |
| [m913](solved/m913/README.md) — Ch. 41 Problem 31(ii) | Negative in ZFC: an infinite discrete hereditarily non-topologizable group times the circle is nondiscrete, categorically compact and noncompact. Explicit quotient-fiber and product transfer; Klyachko–Olshanskii–Osin (2013) and Dikranjan–Uspenskij credited. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49475679681). | [Recovering closed subgroup projections from kernel quotients](PROOF-TOOLS.md#recovering-closed-subgroup-projections-from-kernel-quotients) |
| [m1407](solved/m1407/README.md) — scattered compact means | Negative: project local-capture simplification replacing Claim 2's longer pigeonhole step; published Banakh–Bonnet–Kubiś result and club method credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49146560943). | [Propagating a local capture along an ordinal club](solved/m1407/README.md) |
| [m1451](solved/m1451/README.md) — total hyperbolic volume of Cantor complements | Negative: independent finite clopen separator proof excludes a finite cusp exhaustion without invoking identification of the end space; classical cusp theorem credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166251531). | [Using finite clopen partitions to obstruct a cusp exhaustion](solved/m1451/README.md) |
| [m1461](solved/m1461/README.md) — Ch. 63 Q1.3, separable continuous function universals | Exact iff criterion via countably many continuous functions and compatible finite local uniform tests; canonical subspace of beta N. [Independent Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166854260/job/151248276431). | [Recovering a function universal from finite uniform traces](solved/m1461/README.md) |
| [m1474](solved/m1474/README.md) — Ch. 63 Q2.4, embeddability orders in Polish spaces | Structural ZFC answer: hereditary powerset realization in every continuum-sized subspace of a Polish space; Cantor-free cofinality exceeds the continuum; no coatom below the Cantor class. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49170414133). | [Realizing embeddability subsets inside a Polish carrier](solved/m1474/README.md) |
| [m1523](solved/m1523/README.md) — Ch. 65 Problem 5.5 | Equivalent to the Suslin Hypothesis: project countable-frontier verification of the published ray compactification counterexample, with the published metrizability theorem for the affirmative direction. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49201285687); credited reconstruction, no priority claim. | [Controlling the frontier of a ray compactification](solved/m1523/README.md) |
| [m1566](solved/m1566/README.md) — Ch. 66 Q4.1 | Negative in ZFC for lambda-spaces; the universal cardinal-restricted alternative is equivalent to b = aleph_1. Explicit eventual-growth chain and perfect-set obstruction. Reznichenko (2008) credited. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49311578608). | [Building an eventual-growth chain and excluding perfect subsets](solved/m1566/README.md) |
| [m1603](solved/m1603/README.md) | Q10. Both movable and nonmovable Hausdorff limits occur with the same homotopy types, by attaching lifted arcs. Written proof with Lean kernel. | [Attaching lifted arcs while preserving the chosen homotopy type](solved/m1603/README.md) |
| [m1605](solved/m1605/README.md) | Q12. Negative. A Boolean group can have a discontinuous character although every strict refinement makes all characters continuous. Written proof with Lean kernel. | [Comparing the characters made continuous by strict refinements](solved/m1605/README.md) |

### Exact project answers to individual clauses (not counted as full numbered resolutions)

- [m143 — literal printed-extract variant](solved/m143/README.md#edition-and-notation-control): independent negative finite-carrier variant from m129; canonical draft answer remains literature-only. No duplicate count.

- [m1402 (P1010) — exact finite gap between extension constants](research/LipschitzCutCompatibility/README.md): the ten-point example refutes universal equality, with λ = 1 and Λ = 15/14 ([Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49473760653)). The general comparison asked in the book remains pending.

Additional project subcase proofs (not counted): [m1472–m1473, universality transfer and quotient obstruction](research/M1472-M1473-Transfer.md); [m1475, higher-cardinal Hausdorff representation](research/M1475/README.md), with [audited closed-graph kernels](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173244200).

| Book question | Proved result |
|---|---|
| [m1477](solved/m1477/README.md) — Ch. 63 Q2.7, bottleneck cross sections | Exact unrestricted minimum five; exact countably infinite bottleneck number three. For arbitrary infinite cardinality, general and conditional lower bounds are proved; the exact uncountable-cardinal values remain undetermined. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49169731353). |
| [m1495](solved/m1495/README.md) — Ch. 63 Q4.3, finite nonisolated remainder | Exact finite-defect criterion and classification modulo finite differences; finite-group actions always admit invariant compact Hausdorff topologies. [Kernel and detector audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173238870). Not a full marginal classification. |

</details>

## Solutions from the literature

<details>
<summary>Expand the complete literature list</summary>


Literature-only answers. For published antecedents to our project proofs, see [proof provenance](research/DUAL-SOLUTIONS.md).


| Problem | Result |
|---|---|
| [P13](solved/P13/README.md) — Souslin line that is not monotonically Lindelöf | Negative, Gruenhage (2008) |
| [P15](solved/P15/README.md) — monotone covering properties | Negative, Gruenhage (2008) |
| [P16](solved/P16/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) |
| [P17](solved/P17/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) |
| [P32](solved/P32/README.md) — wcU metrizability | Affirmative, van Wouwe (1979) and Gruenhage–Zenor (2009) |
| [P52](solved/P52/README.md) — universal bound on extent | Negative, Song (2003) |
| [P64 — trivial concordance for finite targets](solved/P64/README.md) | Negative, Jordan (2012): the discrete two-point space is not a universal target |
| [P75 — real-concordant nonconsonant example](solved/P75/README.md) | Affirmative, Francis Jordan (2011). |
| [m100](https://doi.org/10.1016/j.topol.2010.04.010) — Ch. 4 Q15 — paracompactness | Affirmative in ZFC in both alternatives, using Liu–Lin (2010), Corollary 3.3. |
| [m101](https://doi.org/10.1016/j.topol.2010.04.010) — Ch. 4 Q15 — meta-Lindelöfness | Affirmative in ZFC: the paracompactness result yields this separate clause. |
| [m227](solved/m227/README.md) | Ch. 9 Q4.1(j). Yes under CH. Borel diagram setting (j) by Miller–Tsaban–Zdomskyy, Theorem 4.2. |
| [m241](solved/m241/README.md) | Ch. 9 Q6.7. Yes consistently. Menger is productive for metrizable spaces in the Miller model by Zdomskyy. |
| [m289](solved/m289/README.md) — Ch. 9 Problem 9.2 | Independent of ZFC (relative consistency): Peng (2023) gives a CH counterexample to Scheepers' equivalence; Miller–Tsaban (2010), Corollary 4.4, gives the positive Laver model. [Source](https://doi.org/10.1090/tran/8787). |
| [m299](solved/m299/README.md) | Ch. 9 Q11.1. No, p = t in ZFC by Malliaris–Shelah. |
| [m302](https://arxiv.org/abs/1208.5424) — the partition pseudointersection number | Equality with the tower number follows from Malliaris–Shelah and the book’s inequalities. |
| [m218](solved/m218/README.md) — Ch. 9 Problem 3.1, Existence of a nontrivial S1(Γ,Γ) set | Independent relative to ZFC consistency; existence under CH, nonexistence in the Laver model. A. W. Miller and B. Tsaban, Point-cofinite covers in the Laver model, Proc. Amer. Math. Soc. 138 (2010), Theorems 2.3 and 3.6. |
| [m230](solved/m230/README.md) — Ch. 9 Problem 5.1, Gerlits–Nagy δ versus γ | Independent for sets of reals, relative to ZFC consistency. S. Bardyla, J. Šupina and L. Zdomskyy, Ideal approach to convergence in functional spaces, Trans. Amer. Math. Soc. 376 (2023), 8495–8528, Theorem 3.1. |
| [m231](solved/m231/README.md) — Ch. 9 Problem 5.2, Increasing unions of γ-sets | Affirmative in ZFC. F. Jordan, as credited in T. Orenshtein and B. Tsaban, Linear σ-additivity and some applications, Trans. Amer. Math. Soc. 363 (2011), 3621–3637, Theorem 2.8. |
| [m108](solved/m108/README.md) — Ch. 5 Q1 | Negative under CH (Kulesza–Levy–Nyikos, 1991); affirmative in a forcing model obtained from a supercompact cardinal (Barman–Dow–Pichardo-Mendoza, 2011). Relative consistency in both directions, with the stronger hypothesis explicit. |
| [m131](solved/m131/README.md) — Ch. 6 Q3, Squares of one-point compactified Psi spaces | For an almost disjoint family of cardinality aleph_1 the square is LΣ(3), not LΣ(4) (exact finite rank). F. Casarrubias Segura, O. Okunev, C. G. Paniagua Ramírez, Some results on LΣ(κ)-spaces, Comment. Math. Univ. Carolin. 49 (2008), 667–675, Theorem 1.9. |
| [m132](solved/m132/README.md) — Ch. 6 Q4, Finite-rank Lindelöf Sigma topological groups | Affirmative in ZFC: every LΣ(≤n) topological group for finite n has countable network. O. Okunev and A. Hernández Rendón, On LΣ(n)-spaces: Gδ-points and tightness, Topology Appl. 157 (2010), 1491–1494, Corollary 7. |
| [m133](solved/m133/README.md) — Ch. 6 Q5, Countable networks recovered from finite-rank Cp(X) | Affirmative in ZFC: if Cp(X) is LΣ(≤n) for finite n, then X has countable network. O. Okunev and A. Hernández Rendón, On LΣ(n)-spaces: Gδ-points and tightness, Topology Appl. 157 (2010), 1491–1494, Corollary 7 and its stated application to Problem 5. |
| [m134](solved/m134/README.md) — Ch. 6 Q6, Rosenthal compacta and LΣ(≤ω) | Negative in ZFC, even for separable Rosenthal compacta. A. Avilés and M. Krupski, Some examples concerning LΣ(≤ω) and metrizably fibered compacta, Israel J. Math. 271 (2026), 155–186, Example A; author preprint arXiv:2307.05271v2, Lemma 3.2 and Theorem 3.3. |
| [m139](solved/m139/README.md) — Ch. 6 Q11, Tightness of finite-rank Lindelöf Sigma spaces | Negative in ZFC: finite exact rank implies countable tightness. O. Okunev and A. Hernández Rendón, On LΣ(n)-spaces: Gδ-points and tightness, Topology Appl. 157 (2010), 1491–1494, Theorem 9. |
| [m143](solved/m143/README.md) — Ch. 6 Q15, Alexandroff duplicate | Affirmative for draft LΣ(≤ω), Casarrubias–Okunev–Paniagua (2008), Theorem 3.1. Literal printed <ω variant discussed separately. |
| [m177](solved/m177/README.md) — Ch. 7 Q26 first clause: extraresolvable but not maximally resolvable | Affirmative in ZFC; Juhász–Shelah–Soukup (2009), Theorems 2–3; Comfort–Hu (2010), Theorem 4.2(iv). |
| [m179](solved/m179/README.md) — Ch. 7 Q27: compact first-countable extraresolvable space | Affirmative in ZFC; García-Ferreira–Hrušák (2012), Theorem 4.1, even strongly extraresolvable. |
| [m334](solved/m334/README.md) — Ch. 13 Q10, Countable unions of D-spaces | Affirmative in ZFC: a countably compact countable union of D-subspaces is compact. J. Gerlits, I. Juhász, Z. Szentmiklóssy, Two improvements on Tkačenko's addition theorem, Comment. Math. Univ. Carolin. 46 (2005), 705–710, Theorem 2.1. |
| [m424](https://www.matmor.unam.mx/~michael/preprints_files/Frechet-malykhin.pdf) — Ch. 23 Q4 — metrizability of countable Fréchet groups | Affirmative consistency answer, Hrušák–Ramos-García (2014). |
| [m505](solved/m505/README.md) | Ch. 29 Q1.1. No in ZFC for Hausdorff factors by Nyikos–Vaughan (1992). |
| [m515](solved/m515/README.md) — Ch. 30, Conjecture 8 | Negative in ZFC: Illanes (2017), Theorem 2.1 and chainable examples with R²-subcontinua, refutes the connected-neighborhood conjecture even without requiring the neighborhoods to be open. |
| [m522](solved/m522/README.md) — Ch. 30, Problem 15 | Affirmative in ZFC: David Lipham constructs a completely regular widely connected space of size 2^κ for every infinite κ. |
| [m653](https://www.impan.pl/shop/en/publication/transaction/download/product/89214) — chainability under the three weakened conditions | Negative: Hoehn’s span-zero non-chainable plane continuum. |
| [m657](https://arxiv.org/abs/1409.6324) — circle-likeness of homogeneous plane continua | Affirmative by the Hoehn–Oversteegen classification. |
| [m876](https://arxiv.org/abs/1510.03604) — closed embeddings in finite-dimensional groups | Negative, Banakh–Zdomskyy. |
| [P995](solved/P995/README.md) — equivariant compactifications | Negative, van Mill (2009) |
| [m997](https://arxiv.org/abs/math/0606373) — Ch. 43 Q7.7 — metrizable enveloping semigroups | Affirmative, Glasner–Megrelishvili–Uspenskij; already cited in the book. |
| [m850](solved/m850/README.md) — Ch. 40 Problem 3.2 (ATB) | All point-separating character subgroups A; explicitly answered in the book, Discussion 3.3(a). |
| [m609](solved/m609/README.md) — Ch. 32 Problem 38 | Affirmative in ZFC: Herrera-Carrasco–Illanes–López–Macías-Romero proved uniqueness for dendrites with closed endpoint set; Illanes (2009) extends the second carrier to arbitrary metric continua. [Source](https://topology.nipissingu.ca/tp/reprints/v34/tp34007.pdf). |
| [m690](solved/m690/README.md) — Ch. 35 Problem 3 | Affirmative for nondegenerate dendrites: Wright (2011) characterizes monotonely homogeneous dendrites by containment of Omiljanowski's L0. Published abstract checked; full proof not accessed. [Source](https://doi.org/10.1216/RMJ-2011-41-6-2057). |
| [m698](solved/m698/README.md) — Ch. 35 Problem 10 | Affirmative: Wright (2009) proves discreteness of the branch set for a dendrite contained in all its monotone dendrite preimages. Published abstract checked; full proof not accessed. [Source](https://doi.org/10.1016/j.topol.2008.09.002). |
| [m379](solved/m379/README.md) — Ch. 17 Q11 | Affirmative in ZFC: Gutev–Nogura (2010), Example 4.4, constructs a Hausdorff non-zero-dimensional space with dense full Vietoris selection values; the chapter does not require regularity. Direct published answer. [Source](https://www.sciencedirect.com/science/article/pii/S0166864109002016). |
| [m702](solved/m702/README.md) — Ch. 35 Problem 14 | Published complete classification: the arc and all 1/3-homogeneous dendrites (Acosta–Pacheco-Juarez, 2017). Equivalence to the book's orbit condition checked; full classification list and proof not accessed. [Source](https://doi.org/10.1016/j.topol.2017.01.003). |
| [m737](solved/m737/README.md) — Ch. 35 Problem 41(a) | Affirmative in ZFC: Naranjo-Murillo (2021) reports a planar contractible non-selectible dendroid that even admits a hyperspace retraction. Published abstract checked; full construction not independently replayed. [Source](https://doi.org/10.1016/j.topol.2020.107532). |
| [m742](solved/m742/README.md) — Ch. 35 Problem 44 | Affirmative for every nondegenerate dendrite: its selection space is homeomorphic to Hilbert space ell^2 (Cauty, 2008); singleton exception explicit. Published abstract checked. [Source](https://doi.org/10.1016/j.topol.2006.11.012). |
| [m808](solved/m808/README.md) — Ch. 38 Q1 | Yes: every SFSIN group is SIN. Peng–Xie–Yang (2026 preprint). |
| [m809](solved/m809/README.md) — Ch. 38 Q2 | Yes: every FSIN group is SIN. Peng–Xie–Yang (2026 preprint). |
| [m810](solved/m810/README.md) — Ch. 38 Q3 | Yes: SFSIN and FSIN coincide. Peng–Xie–Yang (2026 preprint). |
| [m812](solved/m812/README.md) — Ch. 38 Q6 (injective) | No: an injective Polish group need not be FSIN. Peng–Xie–Yang (2026 preprint). |
| [m813](solved/m813/README.md) — Ch. 38 Q6 (bounded) | No: bounded topological groups need not be FSIN. Bouziad (2019); also a 2026 preprint. |
| [m815](solved/m815/README.md) — Ch. 38 Q8 | Yes: left and right precompact subsets of FSIN groups coincide. Peng–Xie–Yang (2026 preprint). |
| [m819](solved/m819/README.md) — Ch. 38 Q12 | Yes: every omega-narrow FSIN group is SIN. Peng–Xie–Yang (2026 preprint). |
| [m820](solved/m820/README.md) — Ch. 38 Q13 | Yes: every countable FSIN group is SIN. Peng–Xie–Yang (2026 preprint). |
| [m861](solved/m861/README.md) — Ch. 40 Q5.5, Existence of a determining-weight threshold | Affirmative in ZFC: the unique threshold is ℵ₁, by the published metrization theorem for determined compact abelian groups. |
| [m862](solved/m862/README.md) — Ch. 40 Q5.5, Comparison of the threshold with non(N) | Independent relative to consistency of ZFC: the proposed equality holds iff non(N)=ℵ₁, true under CH and false under MA + ¬CH. |
| [m863](solved/m863/README.md) — Ch. 40 Q5.5, Identification of the threshold with ℵ₁ | Affirmative in ZFC: determined compact abelian groups are exactly the metrizable ones, so κ=ℵ₁. |
| [m912](solved/m912/README.md) — Ch. 41 Problem 31(i), Categorical compactness versus compactness | Negative in ZFC: infinite discrete categorically compact groups exist, by Klyachko–Olshanskii–Osin (2013), Theorem 1.2(a). |
| [m916](solved/m916/README.md) — Ch. 41 Q34, Algebraic constraints on discrete categorically compact groups | Negative in ZFC in all four variants: finite, finitely generated, bounded exponent and countable, by Klyachko–Olshanskii–Osin (2013), Theorem 1.2. |
| [m981](solved/m981/README.md) — Ch. 43 Q6.3 | Affirmative: the additive group of c₀ is not reflexively representable (Ferri–Galindo, 2009, Theorem 2.4). |
| [m982](solved/m982/README.md) — Ch. 43 Q6.4 | Negative: the Banach space c₀ with its additive group topology is a counterexample (Ferri–Galindo, 2009). |
| [m983](solved/m983/README.md) — Ch. 43 Q6.5 | Negative: c₀ admits no uniform embedding into a reflexive Banach space (Kalton, 2007). |
| [m984](solved/m984/README.md) — Ch. 43 Q6.7 | Negative for both c₀ and C([0,1]); use the Ferri–Galindo obstruction and restriction to the isometric additive subgroup c₀. |
| [m962](solved/m962/README.md) — Ch. 43 Q2.2 | Ch. 43 Q2.2. Existence: a continuous action of a countable metrizable group on the rationals has no nontrivial equivariant compactification (Pestov, arXiv:1601.03084). Published external answer. |
| [m840](solved/m840/README.md) — Ch. 40 P2.2 (AC') | Classical algebraic iff for compactifiable abelian groups: products of finite cyclic prime-power groups, Prüfer groups, p-adic integers and additive reals, with each Prüfer multiplicity bounded by the real multiplicity. Fuchs (1969), p.436; book Discussion 2.3(c). Direct published answer. [Source](https://doi.org/10.1017/S1446788700007369). |
| [m969](solved/m969/README.md) — Ch. 43 Q2.9 | Negative in ZFC: a free action of the two-element group has an orbit-space compactification that cannot be lifted. Direct external AI-assisted Lean solution TBE-OP-1979 (Topology by Example); no independent local replay. [Source](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp1979.html). |
| [m988](solved/m988/README.md) — Ch. 43 Q6.12 | Negative: ℓ₁ is reflexively representable but has a quotient isomorphic to c₀, which is not (Ferri–Galindo, 2009, Remark 2.5). |
| [m990](solved/m990/README.md) — Ch. 43 Q6.14 | Affirmative in both variants: Homeo(Lelek fan) is a nontrivial totally disconnected Polish group, WAP-trivial by Ben Yaacov–Tsankov and SUC-trivial by Ibarlucía, Corollary 4.16. It cannot contain the path-connected interval homeomorphism group. |
| [m1004](solved/m1004/README.md) — Ch. 44 Q6, Divisibility of Iso(U) | Negative in ZFC: an isometry has no n-th root for any integer n > 1. J. Melleray, Some geometric and dynamical properties of the Urysohn space, Topology and its Applications 155 (2008), 1531–1560, Theorem 5.3. |
| [m1005](solved/m1005/README.md) — Ch. 44 Q7, Generic minimal almost periodicity | Affirmative in ZFC: a generic closed cyclic subgroup of Iso(U) is minimally almost periodic. J. Melleray and T. Tsankov, Generic representations of abelian groups and extreme amenability, Israel Journal of Mathematics 198 (2013), Theorems 1.4 and 6.3. |
| [m1006](solved/m1006/README.md) — Ch. 44 Q8, Generic extreme amenability | Affirmative in ZFC: a generic closed cyclic subgroup of Iso(U) is extremely amenable. J. Melleray and T. Tsankov, Generic representations of abelian groups and extreme amenability, Israel Journal of Mathematics 198 (2013), Theorems 1.4 and 6.3. |
| [m1025](solved/m1025/README.md) — Ch. 44 Q27, Oscillation stability of the Urysohn sphere | Affirmative in ZFC. L. Nguyen Van Thé and N. W. Sauer, The Urysohn sphere is oscillation stable, Geometric and Functional Analysis 19 (2009), 536–557, Theorem 1. |
| [m1026](solved/m1026/README.md) — Ch. 44 Q28, Oscillation stability for finite integer distances | Affirmative in ZFC for every integer n >= 4 (in fact every positive n). L. Nguyen Van Thé and N. W. Sauer, The Urysohn sphere is oscillation stable, Geometric and Functional Analysis 19 (2009), 536–557, Theorem 2. |
| [m1031](solved/m1031/README.md) — Ch. 44 Q33, co-universal Polish group | Affirmative in ZFC; Ding (2012), Theorem 3.4 of arXiv:1109.2283. |
| [P1002](solved/P1002/README.md) — realization of ordinals | Affirmative, Wu–Zhu–Radul (2022) |
| [P1009](solved/P1009/README.md) — pseudometric extension | Negative, Repovš–Zarichnyi (2012) |
| [m1055](solved/m1055/README.md) | Ch. 46 Q2. Affirmative: Penrose tiling space has finite polyhedral shape (Kalugin 2005; Clark–Hunton 2012, Remark 5.3). |
| [m1076](solved/m1076/README.md) | Ch. 47 Problem 7. Complete classification by Devaney–Pilgrim (2009): equal escape-time Sierpinski holes are conjugate on Julia sets exactly when their centers differ by a squared (n−1)st root of unity or its composition with complex conjugation. |
| [m1140](solved/m1140/README.md) | Ch. 50 Q7.1. Yes by Pfitzner’s boundary theorem. |
| [m1152](solved/m1152/README.md) | Ch. 52 Q5(a). Yes consistently, by Brech–Koszmider in the Cohen model. |
| [m1153](solved/m1153/README.md) | Ch. 52 Q5(b). Yes, the omitted space can be C([0,ω₂]) by Brech–Koszmider. |
| [m1154](solved/m1154/README.md) | Ch. 52 Q6. Independent by Brech–Koszmider and the CH universality theorem. |
| [m1162](solved/m1162/README.md) | Ch. 52 Q12. No. Plebanek and Salguero Alarcón give a 1-complemented counterexample. |
| [m1164](solved/m1164/README.md) | Ch. 52 Q14. Yes. Koszmider’s clopen chain gives mutual complemented embeddings without isomorphism. |
| [m1305](solved/m1305/README.md) — Ch. 56 Q9.7 | Affirmative: GH([0,1]) is homeomorphic to the Hilbert cube, by S. A. Antonyan, Advances in Mathematics 363 (2020), 106977, Theorem 7.5/Corollary 7.6; scaling the unit ball. External-only. |
| [m1332](solved/m1332/README.md) — Ch. 57 Q17 | Affirmative existence in ZFC: van Mill–Pol (2010) give a separable metric X with dim X=3 and dim(A×B)=1; Dranishnikov–Levin (2014) give compact metric counterexamples to the proposed upper bound as well. External-only. |
| [m1419](solved/m1419/README.md) — Ch. 60 Q4.5: central subsets of Z⁴ | Exact value 12; Banakh–Chervak (2011), Theorem 2(4). |
| [m1445](solved/m1445/README.md) — Ch. 62 Q4: wild Cantor sets of arbitrary possible Hausdorff dimension | Affirmative in ZFC for n≥4 and all s∈[n−2,n], even with ambient homogeneity; Rushing (1992), Theorem 3. |
| [m1446](solved/m1446/README.md) — Ch. 62 Q5: bounded local genus, rigid, simply connected complement | Affirmative in ZFC, with local and global genus 1; Garity–Repovš–Wright, Theorem 4.2 and Theorem 5.1. |
| [m1447](solved/m1447/README.md) — Ch. 62 Q6: modified Bing–Whitehead construction giving rigid Cantor sets | Affirmative in ZFC by Garity–Repovš–Wright, Theorem 4.2. |
| [m1448](solved/m1448/README.md) — Ch. 62 Q7: infinite differences in Bing–Whitehead constructions | Affirmative in ZFC; Garity–Repovš–Wright–Željko (2011), Theorem 2.5 and Remark 2.6. |
| [m1457](solved/m1457/README.md) — Ch. 62 Q14: inequivalent rigid Cantor sets with same complement fundamental group | Affirmative in ZFC, even rigid and simply connected; Garity–Repovš, Theorem 1.2 and following discussion. |
| [m1480](solved/m1480/README.md) — Ch. 63 Q3.3: a monotone covering version of countable paracompactness | Affirmative: monotone shrinking of countable increasing open covers is equivalent to MCP; Good–Haynes (2007), Theorem 3(4). |
| [m1485](solved/m1485/README.md) — Ch. 63 Q3.8: a normal space with Dowker square in ZFC | Affirmative in ZFC: Rudin's Dowker space has normal square by Szeptycki (2010), and its square is not countably paracompact. |
| [m1488](solved/m1488/README.md) — Ch. 63 Q3.11: a Dowker space with Dowker square | Affirmative in ZFC: the same Rudin–Szeptycki example is Dowker and has Dowker square. |
| [m1504](solved/m1504/README.md) — Ch. 65 Problem 2.2 | Affirmative in ZFC: for finite-dimensional compacta, Dydak–Levin (2009), Corollary 4.8, gives RP² as absolute extensor when dim_Z₂ X≤1. |
| [m1512](solved/m1512/README.md) — Ch. 65 Problem 3.3 | Affirmative in ZFC: Gutev–Valov (2009), Theorem 1.1, gives disjoint closed sections of the open surjection. |
| [m1513](solved/m1513/README.md) — Ch. 65 Problem 3.4 | Affirmative in ZFC: Gutev–Valov (2009), Corollary 4.3, gives a compact-valued upper semicontinuous proper multiselection. |
| [m1530](solved/m1530/README.md) — Ch. 66 Q1.3 | Affirmative in ZFC: Poór–Rinot (2025), Theorem A and Lemma 5.21(3), give a group with a nonalgebraic unconditionally closed set. |
| [m1538](solved/m1538/README.md) — Ch. 66 Q1.11 | Affirmative in ZFC: Sipacheva (2026) constructs strongly zero-dimensional groups whose product has positive covering dimension. |
| [m1578](solved/m1578/README.md) — Ch. 67 Q8 | Affirmative for the general metrizability question; negative for monotone compactness of the double-arrow space (Gruenhage, 2009, Theorem 0.1). |
| [m1584](https://doi.org/10.1016/j.topol.2011.05.027) — Ch. 68 Q4 — point-regular cs*-networks | Affirmative, An–Tuyen (2011). |
| [m1586](solved/m1586/README.md) — Ch. 68 Q6, Connected first-countable open images | Affirmative in ZFC: every connected first-countable Hausdorff space is a continuous open image of a connected metrizable space. V. Smolin, Every connected first countable T₁-space is a continuous open image of a connected metrizable space, Acta Math. Hungar. 174 (2024), 266–273; Theorem 4 in arXiv:2404.00580. |
| [m1592](solved/m1592/README.md) — Ch. 68 Q12 | Affirmative: a regular space with a sigma-CF* pseudo-base is an aleph-zero space or has only finite compact subsets. Sakai (2010). [Source](https://doi.org/10.1016/j.topol.2009.04.038). |
| [m1598](solved/m1598/README.md) — Ch. 69 Problem 5 | Periodic in dimension three for isolated invariant fixed points; arbitrary Dold sequences in dimensions at least three without invariant isolation. Published results with a project Lean audit of product iteration and isolation. |
| [m1604](solved/m1604/README.md) — Ch. 69 Q11 — Coarse equivalence of countable abelian torsion groups | Two classes if finite groups are included: finite groups and countably infinite groups. Banakh–Zarichnyi (2011), Corollary 8. |

[Index of our solutions](solved/ours/README.md) · [Index of solutions from the literature](solved/previous/README.md).

The remaining questions are not necessarily open: their status still needs review. Malykhin's independence result is listed separately from affirmative or negative answers in ZFC.

</details>

## Research index

- Regenerate the two browsing indexes from the ledgers and the curated solution list: `node research/build-navigation.mjs`. Use `--check` to detect stale generated pages.

- [Partial results and proof dependencies](research/PARTIAL-RESULTS.md): proved cases, intermediate theorems, obstructions and the exact remaining steps, organized by problem.
- [Proof Tools We Found](PROOF-TOOLS.md) · [Elementary difference possibility tree](research/EquivariantProfileRecovery/POSSIBILITY-TREE.md) · [Problem registry](PROBLEMS.md) · [Methodology](METHODOLOGY.md).
- [Research archive](https://github.com/luiscnoguera/Topology-Open-Problems/tree/archive/main-research-2026-12-14): historical research notes, experiments, datasets, and regression tests.
