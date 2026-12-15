# Our solutions

[Compact index by proof tool](BY-METHOD.md) · [All problems by number](../../research/PROBLEMS-BY-NUMBER.md)

Each group names the proof step used in those solutions. Follow its heading for the argument, hypotheses and reuse examples. When a proof uses more than one tool, it is listed once under a main step. Case-specific arguments have their own proof links. This organization does not change the marginal count.

### [Separating opposite colors by countable labels and open sides](../../PROOF-TOOLS.md#separating-opposite-colors-by-countable-labels-and-open-sides)

| Problem | Contribution | Verification |
|---|---|---|
| [P4](../P4/README.md) | Order characterization of separable metric cleavability by paired converging sequences. | [Lean core](../P4/Arms.lean#L47) |
| [P5](../P5/README.md) | Order characterization of divisibility by open sets by one-sided convergence. | [Lean core](../P4/Arms.lean#L26) |
| [P6](../P6/README.md) | Real cleavability iff separable metric cleavability and countably many nondegenerate components (at most). | [Lean core](../P6/Insertion.lean#L44) |

### [Transferring monotone covering properties to ordered subspaces](../../PROOF-TOOLS.md#transferring-monotone-covering-properties-to-ordered-subspaces)

| Problem | Contribution | Verification |
|---|---|---|
| [P10](../P10/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). | [`P10_book`](../../research/lean-completion/MonotoneBook.lean) — both directions, conditional on Gruenhage (2008), Theorem 5.1; [clean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49136121759). |
| [P11](../P11/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). | [`P11_book`](../../research/lean-completion/MonotoneBook.lean) — both directions, conditional on Gruenhage (2008), Theorem 5.1; [clean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49136121759). |
| [P12](../P12/README.md) | Conditional in ZFC: complete a Souslin line to a compact LOTS, then transfer hereditary Lindelöfness and first countability to apply Gruenhage’s theorem on every subspace. | [Written reconstruction and audited reductions](../../solved/derived/RelationalCertificates/MonotoneCovering.md) |
| [P14](../P14/README.md) | Affirmative in ZFC: recover hereditary Lindelöfness and first countability of every subspace, then apply Gruenhage’s theorem. | [Lean transfer and published input](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48454413055) |

### [Detecting the off-diagonal with countable cuts](../../PROOF-TOOLS.md#detecting-the-off-diagonal-with-countable-cuts)

| Problem | Contribution | Verification |
|---|---|---|
| [P18](../P18/README.md) | A compact lexicographic counterexample | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48415253712) |
| [P19](../P19/README.md) | No dense Lindelöf off-diagonal subspace of a Souslin space | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48414336678) |
| [P20](../P20/README.md) | Affirmative in ZFC, combining two published results | [Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438080252) |
| [m1544](../m1544/README.md) | Negative in ZFC for both clauses: pull back relative clopen neighborhoods of zero in the metric value set to a countable clopen uniformity base; Sipacheva's criterion and Kulesza's example contradict embeddability. Earlier direct Topology by Example answer credited. | [Scoped Lean clopen-pullback kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49586141726); written transfer. |

### [Closure steps and counterexamples to admissibility](../../PROOF-TOOLS.md#closure-steps-and-counterexamples-to-admissibility)

| Problem | Contribution | Verification |
|---|---|---|
| [P53 — direct greatest splitting topology](../P53/README.md) | Complete description by finite centered rectangles and saturation closure; extracted corollary of P57/classical convergence | [Five Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48942388896) |
| [P54 — greatest splitting regularity](../P54-P55/README.md) | Negative in ZFC by the project's sequentialization bridge to Schröder's published counterexample (2009) | [`P54_book`](../../research/lean-completion/P54P55Book.lean) — final negative statement with explicit Schröder (2009) dependency; [clean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137321902/job/151154004857). |
| [P55 — greatest splitting Tychonoffness](../P54-P55/README.md) | Negative in ZFC by the same transfer with a discrete target | [`P55_book`](../../research/lean-completion/P54P55Book.lean) — final negative statement with explicit Schröder (2009) dependency; [clean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137321902/job/151154004857). |
| [P56 — given-class test spaces](../P56/README.md) | Necessary and sufficient certificate characterization, both splitting and admissibility | [Lean P56_book](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48937090429); transfinite bound written |
| [P57 — universal test spaces](../P57/README.md) | Necessary and sufficient rectangle and centered-filter characterization | [Lean P57_book](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48937090429); transfinite bound written |
| [P58 — classes closed under greatest splitting](../P58-P59/README.md) | Exact description by class intervals with a hitting condition. [Proof in Lean](../P58-P59/ClassRecovery.lean). | See linked proof and audit. |
| [P59 — class membership and admissibility](../P58-P59/README.md) | Exact description by class intervals with an evaluation condition. [Proof in Lean](../P58-P59/ClassRecovery.lean). | See linked proof and audit. |

### [Building an isolated-point extension from an omission ideal](../../PROOF-TOOLS.md#building-an-isolated-point-extension-from-an-omission-ideal)

| Problem | Contribution | Verification |
|---|---|---|
| [m59](../m59/README.md) | Ch. 3 Problem 7. Negative in ZFC: the two-valued Isbell space on the Arens contour is not regular, by the finite-deletion and full-row closure obstruction. | [Shared six-declaration audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49209792940); actual nonregularity of the code topology; written exactness bridge. |
| [m60](../m60/README.md) | Ch. 3 Problem 7. Negative in ZFC: the same Isbell space with a discrete two-point target is not Tychonoff. | [Shared six-declaration audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49209792940); actual nonregularity of the code topology; written exactness bridge. |
| [P71](../P71/README.md) | Alternative affirmative answer via the project’s sequential fan. | Written proof; [audited core](../P72-P73/README.md). |
| [P72 — point-countable type](../P72-P73/README.md) | ZFC witness: the real-harmonic sequential fan has no compact neighborhood carrier of countable outer character at its vertex | Written proof; [Lean core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48995246123) |
| [P73 — q-spaces](../P72-P73/README.md) | ZFC witness: the same fan is not a q-space | Written proof; [Lean core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48995246123) |
| [P83 — point-countable cs*-networks](../P82-P83/P83-COLUMNS.md) | Negative in ZFC via a Fréchet column space without any uncountable sequential fan subspace | Complete written proof; [Lean core and independent review](../P82-P83/README.md) |

### [Testing function-space topologies on two values and finite patches](../../PROOF-TOOLS.md#testing-function-space-topologies-on-two-values-and-finite-patches)

| Problem | Contribution | Verification |
|---|---|---|
| [P62–P63 — consonance detectors](../P62-P63/README.md) | Characterization for domains with no separation assumptions | [`P62_book`, `P63_book`](../P74/Classification.lean) — exact Sierpinski subspace and Alexandrov counterexample; internal witness, no external mathematical dependency; [clean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137063523/job/151153168129). |
| [P74 — harmonicity and consonance](../P74/README.md) | Z-harmonicity implies consonance for every domain exactly when Z contains a Sierpiński subspace. One domain witnesses every failure. [`classification`](../P74/Classification.lean#L12). | See linked Lean theorem. |
| [P76 — consonance](../P76/README.md) | For a domain with a clopen basis, every nonindiscrete target detects consonance. A separate sufficient criterion uses sequential convergence of clopen masks. [`sequential_consonant`](../P76/MaskConvergence.lean#L355). | See linked Lean theorem. |

### [Comparing fixed-target tests with local compactness conditions](../../PROOF-TOOLS.md#comparing-fixed-target-tests-with-local-compactness-conditions)

| Problem | Contribution | Verification |
|---|---|---|
| [P77 — concordance](../P77-P78/README.md) | For a Z-concordant domain, concordance is equivalent to corecompactness. [`P77_assuming`](../P77-P78/Domain.lean#L520). | See linked Lean theorem. |
| [P78 — harmonicity](../P77-P78/README.md) | For a Z-harmonic domain, harmonicity is equivalent to having a basis of compact neighborhoods at every point. [`P78_assuming`](../P77-P78/Domain.lean#L524). | See linked Lean theorem. |

### [Recovering one presentation from return patches and colored rectangles](../../PROOF-TOOLS.md#recovering-one-presentation-from-return-patches-and-colored-rectangles)

| Problem | Contribution | Verification |
|---|---|---|
| [P79 — real harmonicity](../P79/README.md) | Full-scope characterization by a common source map satisfying both certificates. [Proof in Lean](../P79/P79CommonPresentation.lean). | See linked proof and audit. |
| [P80 — real consonance](../P80/README.md) | Full-scope characterization by return-patch maps. [Proof in Lean](../P80/P80ReturnPatches.lean). | See linked proof and audit. |
| [P81 — real concordance](../P81/README.md) | Exact map characterization with no separation assumptions on the destination | [Integrated Lean theorem](../P81/P81CoverBook.lean#L162) · [audit](../P81/P81CoverBook-axioms.txt) |

### [Reindexing coarse covers with one scale budget per stage](../../PROOF-TOOLS.md#reindexing-coarse-covers-with-one-scale-budget-per-stage)

| Problem | Contribution | Verification |
|---|---|---|
| [P1003](../P1003/README.md) | Alternative product proof via P1004’s ordinal obstruction calculus. | [Lean proof and audit](../P1003/README.md). |
| [P1004](../P1004/README.md) | An explicit ordinal bound developed in the project | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183) |
| [P1006](../P1006/README.md) | Affirmative: explicit separated proper-net adaptation and audited proper target; Higes–Mitra's laminar metric method credited; numbering caveat retained. | [Existing audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663) |
| [P1007](../P1007/README.md) | Alternative coarse characterization of asymptotic dimension by an integer-valued metric. No preservation of the original topology is claimed. | [Lean proof and audit](../P1007/README.md). |

### [Splitting a growing budget into two bounded phase tests](../../PROOF-TOOLS.md#splitting-a-growing-budget-into-two-bounded-phase-tests)

| Problem | Contribution | Verification |
|---|---|---|
| [m116](../m116/README.md) | Affirmative C*- to C-embedding via two-channel tail oscillations, all infinite products of nontrivial factors | [Four Lean kernels and one detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49163402558); complete written proof. |
| [m118](../m118/README.md) | Affirmative P^γ-embedding for every infinite γ, by m116 plus the authors' proved transfer | [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49163402558); credited normal-cover proof. |

### [Collapsing an endpoint variation by a closed equivalence relation](../../PROOF-TOOLS.md#collapsing-an-endpoint-variation-by-a-closed-equivalence-relation)

| Problem | Contribution | Verification |
|---|---|---|
| [m141](../m141/README.md) | Negative: finite-valued USC image of an LΣ(≤ω) compactum need not belong to LΣ(≤ω) | [Two Lean kernels and two detector replays](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49161159904); written geometry and credited Avilés–Krupski dependency. |
| [m142](../m142/README.md) | Negative: compact metrizable-valued USC images; the same three-point counterexample | [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49161159904). |

### [Writing selection principles as membership matrices](../../PROOF-TOOLS.md#writing-selection-principles-as-membership-matrices)

| Problem | Contribution | Verification |
|---|---|---|
| [m213](../m213-m214-m273/README.md#m213-both-consistency-directions) | Ch. 9 Q2.1(1). Relative independence: Scheepers versus finite gamma-to-omega selection; Peng's CH counterexample and Miller-model finite-power transfer, credited Peng and Zdomskyy. | Written proof + [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216) |
| [m214](../m213-m214-m273/README.md#m214-finite-capture-without-forcing-or-product-assumptions) | Ch. 9 Q2.1(2). Affirmative in ZFC: Hurewicz implies finite gamma-to-omega selection; indexed nested-interval reconstruction, credited Peng and Tsaban. | Written proof + [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216) |

### [Padding selections along closed layers](../../PROOF-TOOLS.md#padding-selections-along-closed-layers)

| Problem | Contribution | Verification |
|---|---|---|
| [m234](../m234/README.md) | Fσ heredity of Sfin(Γ,Ω). Affirmative in ZFC; direct diagonal padding, prior answer credited to Orenshtein–Tsaban (2011), Corollary 2.4. | [Four audited core lemmas](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49197665092); written proof |
| [m235](../m235/README.md) | Fσ heredity of S1(Γ,Ω). Affirmative in ZFC; direct diagonal padding, prior answer credited to Orenshtein–Tsaban (2011), Corollary 2.4. | [Four audited core lemmas](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49197665092); written proof |

### [Encoding countable cover tests by partial coordinate assignments](../../PROOF-TOOLS.md#encoding-countable-cover-tests-by-partial-coordinate-assignments)

| Problem | Contribution | Verification |
|---|---|---|
| [m239](../m239/README.md) | Q6.5. Negative under CH. One chain modulo finite edits gives two γ-sets with non-Menger product. | [Written + Lean core](../../research/Selection-audit.md) |
| [m240](../m240/README.md) | Q6.6. Negative under CH, even for the square of one Gerlits–Nagy space built from m239. | [Written + Lean core](../../research/Selection-audit.md) |
| [m244](../m244/README.md) | Q6.10. Countable additivity of Sfin(Ω,Ω) in the Miller model and a two-summand obstruction under CH. | [Written + Lean core](../../research/Selection-audit.md) |
| [m273](../m213-m214-m273/README.md#m273-reuse-the-project-counterexample-not-a-new-recursion) | Ch. 9 Q7.9. Relative independence: tagged gamma-set union separates omega from grouped omega selection under CH; equality under Borel's conjecture. Credits Miller–Tsaban–Zdomskyy and Laver. | Written proof + [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216) |

### [Encoding cover membership by a coordinate](../../PROOF-TOOLS.md#encoding-cover-membership-by-a-coordinate)

| Problem | Contribution | Verification |
|---|---|---|
| [m281](../m281-m284/README.md#m281) | Ch. 9 Q8.6. Negative in ZFC: a free-ultrafilter coordinate cover blocks hereditary omega-to-large splitting. Project reconstruction with credit to Tsaban (2004). | [Written reconstruction and Lean-audited combinatorial core](../m281-m284/README.md#verification-and-provenance) |
| [m282](../m281-m284/README.md#m282) | Ch. 9 Q8.6. Negative in ZFC: the same coordinate cover blocks hereditary omega-to-omega splitting. Project reconstruction with credit to Tsaban (2004). | [Written reconstruction and Lean-audited combinatorial core](../m281-m284/README.md#verification-and-provenance) |
| [m283](../m281-m284/README.md#m283) | Ch. 9 Q8.6. Relative independence: a counterexample under CH; consistency of hereditariness by Tsaban’s model. Project reconstruction with credit to Tsaban (2004). | [Written reconstruction and Lean-audited combinatorial core](../m281-m284/README.md#verification-and-provenance) |
| [m284](../m281-m284/README.md#m284) | Ch. 9 Q8.6. Negative in ZFC: a tower coordinate cover has no gamma subcover. Project reconstruction with credit to Tsaban (2004). | [Written reconstruction and Lean-audited combinatorial core](../m281-m284/README.md#verification-and-provenance) |

### [Scheduling additive cover requirements on finite blocks](../../PROOF-TOOLS.md#scheduling-additive-cover-requirements-on-finite-blocks)

| Problem | Contribution | Verification |
|---|---|---|
| [m308](../m308-m311/README.md#m308) | Ch. 9 Q12.5(1). Meager-additive products: grouped-cover allocation, credited Weiss (2009) and Zindulka (2019/2022). | Written proof + [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172) |
| [m309](../m308-m311/README.md#m309) | Ch. 9 Q12.5(2). Null-additive products: square-scheduled bounded rows and summable cubes, credited Weiss (2014) and Shelah (1995). | Written proof + [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172) |
| [m310](../m308-m311/README.md#m310) | Ch. 9 Q12.6(1). Meager-additivity under binary pullback: three-cylinder transfer, credited Weiss (2009) and Zindulka (2019/2022). | Written proof + [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172) |
| [m311](../m308-m311/README.md#m311) | Ch. 9 Q12.6(2). Null-additivity under binary pullback: three-cylinder transfer and bounded rows from published Shelah–Weiss inputs; Zindulka (2026 preprint) prior answer credited. | Written proof + [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172) |

### [Forcing incompatible orders from alternating comparisons](../../PROOF-TOOLS.md#forcing-incompatible-orders-from-alternating-comparisons)

| Problem | Contribution | Verification |
|---|---|---|
| [m370](../m370-m384/README.md#m370) | Ch. 17 Q2, weak orderability. Negative in ZFC: an almost-disjoint tournament space with a continuous weak selection but no coarser linear-order topology. Alternating order comparisons; Hrušák–Martínez-Ruiz (2009), Theorem 2.7, credited. | [Shared Lean core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456); full written proof. |
| [m371](../m370-m384/README.md#m371) | Ch. 17 Q3, locally compact weak orderability. Negative in ZFC: the same tournament Ψ-space is locally compact; the alternating comparisons obstruct every coarser linear-order topology. Hrušák–Martínez-Ruiz (2009) credited. | [Shared Lean core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456); full written proof. |

### [Coding selections by disjoint finite Boolean blocks](../../PROOF-TOOLS.md#coding-selections-by-disjoint-finite-boolean-blocks)

| Problem | Contribution | Verification |
|---|---|---|
| [m420 (Malykhin)](../C23-MALYKHIN/README.md) | Independent relative to ZFC: the project's m421 Boolean finite-block construction under CH gives a countable (hence separable) nonmetrizable Fréchet group; Hrušák–Ramos-García (2014) supply the affirmative consistency model. | [Shared m421 kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49177745875); written construction and credited forcing theorem. |
| [m421](../m421/README.md) | Ch. 23 Q1. Independent. Boolean finite-block construction under CH with simultaneous selection. Hrušák–Ramos-García supply the negative model. | [Lean core](../m421/Blocks.lean) |
| [m1551](../m1551/README.md) | Independent relative to consistency of ZFC: the existential countable Malykhin formulation is answered by the existing m420/m421 proof and Hrušák–Ramos-García's opposite consistency model. Cross-reference, not a new mathematical theorem. | [Existing shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49177745875); same theorem as m420. |

### [Pasting lifts along the turning points of a fold](../../PROOF-TOOLS.md#pasting-lifts-along-the-turning-points-of-a-fold)

| Problem | Contribution | Verification |
|---|---|---|
| [m512](../m512/README.md) | Ch. 30 Conjecture 5. Affirmative for metric finite-dimensional HI continua; false without metrizability. Explicit approximate interval-fold lifting and inverse-limit separation. | [Shared local audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49396517289); complete written topology, external review invited. |
| [m513](../m513/README.md) | Ch. 30 Conjecture 6. Affirmative for metric n-dimensional HI continua: embedding in P^(2n+1); nonmetric counterexample. Same theorem as m512. | [Shared local audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49396517289); complete written topology, external review invited. |

### [Separating size from shape in a cone](../../PROOF-TOOLS.md#separating-size-from-shape-in-a-cone)

| Problem | Contribution | Verification |
|---|---|---|
| [m582](../m582/README.md) | Ch. 32 Problem 11. Affirmative in ZFC for every n≥4 (indeed n≥2): F_n(I) is I × Cone(K_n) by extrema, normalized shape and an explicit square-triangle homeomorphism. | [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49378433891); complete written proof. |
| [m583](../m583/README.md) | Ch. 32 Problem 12. Affirmative in ZFC: for n≥3, arcs and simple m-ods are precisely the finite graphs with cone symmetric products. Published Illanes–Martínez-de-la-Vega–Michalik recognition theorem plus explicit finite-star recognition and radial cone reconstruction. | [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49382598450); complete written credited deduction. |

### [Keeping a primitive cohomology class in a cyclic cover](../../PROOF-TOOLS.md#keeping-a-primitive-cohomology-class-in-a-cyclic-cover)

| Problem | Contribution | Verification |
|---|---|---|
| [m603](../m603/README.md) | Ch. 32 Problem 32. Affirmative in ZFC: an indecomposable one-dimensional continuum X with a monotone circle quotient of F_2(X), constructed by primitive-degree-preserving cyclic graph covers. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49393730913); complete written topology, review invited. |
| [m604](../m604/README.md) | Ch. 32 Problem 33. Affirmative in ZFC: the same indecomposable X is hereditarily unicoherent by the incompatible-sheet obstruction, while F_2(X) is not unicoherent. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49393730913); complete written topology, review invited. |

### [Recovering coordinates of an unordered set in separated regions](../../PROOF-TOOLS.md#recovering-coordinates-of-an-unordered-set-in-separated-regions)

| Problem | Contribution | Verification |
|---|---|---|
| [m610](../m610/README.md) | Ch. 32 Problem 39. Affirmative in ZFC: recover local connectedness and dimension one using separated finite-subset charts; a circle retract contradicts contractibility. Acosta–Hernández-Gutiérrez–Martínez-de-la-Vega credited. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49357490345); complete written proof within stated scope. |
| [m613](../m613/README.md) | Ch. 32 Problem 42. Affirmative in ZFC: finite-subset charts recover a dense triod-free manifold, and boundary recognition excludes genuine two-ended compactifications. Illanes–Martínez-Montejano credited. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49357490345); complete written proof within stated scope. |
| [m614](../m614/README.md) | Ch. 32 Problem 43. Negative in ZFC by the separated K5 × K5 chart and Skopenkov's nonembedding theorem; project reconstruction with published ingredients credited. | [Local Lean audit + replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569); complete written argument. |

### [Replacing a fixed prefix by a tail](../../PROOF-TOOLS.md#replacing-a-fixed-prefix-by-a-tail)

| Problem | Contribution | Verification |
|---|---|---|
| [m633](../m633/README.md) | Ch. 33 Problem 9. Necessary-and-sufficient Kelley criterion for ordinary compact metric inverse limits using stable stage images, uniform projected marked-continuum tests and cofinal diagonal recovery. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49349958564); complete written topology. |
| [m634](../m634/README.md) | Ch. 33 Problem 10. Affirmative in ZFC for all permutation maps: stabilized finite Markov vertex counts yield component lifts and cofinal Kelley witnesses. Beane (2008) credited for the published answer; independent written proof. | [Direct local Lean check](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49353938976/job/151882472474); full topology written. Detector abstained. |
| [m635](../m635/README.md) | Ch. 33 Problem 11. Negative in ZFC: no stationary upper-semicontinuous interval inverse limit is a 2-cell. Fixed-prefix tail-slice reconstruction of Nall's published result, without a surjectivity assumption. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49349958564); complete written topology. |

### [Replacing joint continuity by tests of oscillation](../../PROOF-TOOLS.md#replacing-joint-continuity-by-tests-of-oscillation)

| Problem | Contribution | Verification |
|---|---|---|
| [m1142](../m1142/README.md) | Ch. 50 Q8.2. Namioka spaces characterized by finite incidence tests on open cuts and dense small oscillation. | [Written + Lean lemma](../../research/Compact-trace-audit.md) |
| [m1143](../m1143/README.md) | Ch. 50 Q8.3. Co-Namioka compacta characterized by adjacent cells of Boolean partitions. | [Written + Lean lemma](../../research/Compact-trace-audit.md) |

### [Adding a non-eigenfunction class to a torus factor](../../PROOF-TOOLS.md#adding-a-non-eigenfunction-class-to-a-torus-factor)

| Problem | Contribution | Verification |
|---|---|---|
| [m1057](../m1057/README.md) | Ch. 46 Q4. Negative in ZFC: a large multiple of a Penrose Kronecker factor plus a circle map representing a non-eigenfunction cohomology class gives a torus bundle not homotopic to any Kronecker factor. | [Four audited core declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49211890992); written bundle and cohomology argument. |
| [m1058](../m1058/README.md) | Ch. 46 Q5. Negative in ZFC: the same Penrose torus bundle has totally disconnected fibers and the original tiling flow has pure point discrete spectrum. | [Four audited core declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49211890992); written bundle and cohomology argument. |

### [Making a deformation stay in a fiber and stop on target](../../PROOF-TOOLS.md#making-a-deformation-stay-in-a-fiber-and-stop-on-target)

| Problem | Contribution | Verification |
|---|---|---|
| [m621](../m621/README.md) | Ch. 32 Problem 50. Negative in ZFC: S^1 is not contractible yet its marked-pair copy is a strong deformation retract of F_2(S^1), via the explicit symmetric sum/product segment interpolation. Morton (1967) credited; no priority claim. Complete written proof; audited interpolation/stopping kernels and independent detector replay. | [Six shared Lean declarations and independent detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49320234107); written topology. |
| [m802](../m802/README.md) | Ch. 37 Question 27. Affirmative in ZFC: a continuous minimum Whitney increment and joint inclusion-increasing expansion yield a strong deformation retract onto the ample subcontinua of every homogeneous metric continuum. Effros and Prajs–Whittington credited; complete written proof; audited moving minimum/stopping kernels and independent detector replay. | [Six shared Lean declarations and independent detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49320234107); written topology. |

### [Recovering a point from the family of continua through it](../../PROOF-TOOLS.md#recovering-a-point-from-the-family-of-continua-through-it)

| Problem | Contribution | Verification |
|---|---|---|
| [m622](../m622/README.md) | Ch. 32 Problem 51. Negative in ZFC by marked-point inverse Lipschitz recovery and graph isometry; published answer of Pellicer-Covarrubias credited. | [Local Lean audit + replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569); complete written argument. |
| [m623](../m623/README.md) | Ch. 32 Problem 52. Negative in ZFC by the same marked-point recovery for every finite connected graph; published answer of Pellicer-Covarrubias credited. | [Local Lean audit + replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569); complete written argument. |

### [Reconstructing a dendrite map from marked cuts](../../PROOF-TOOLS.md#reconstructing-a-dendrite-map-from-marked-cuts)

| Problem | Contribution | Verification |
|---|---|---|
| [m691](../m691/README.md) | Ch. 35 P4 (chaotic and strongly chaotic). Structural necessary-and-sufficient countable marked betweenness criteria via finite-cut cells, gap-free order embeddings and small-arc recovery. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49340455330); complete written topology. |
| [m692](../m692/README.md) | Ch. 35 P4 (rigid and strongly rigid). Structural necessary-and-sufficient countable branch-betweenness criteria via automorphisms and gap-free order injections, using the same small-arc recovery. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49340455330); complete written topology. |

### [Lifting small arcs through light fibers](../../PROOF-TOOLS.md#lifting-small-arcs-through-light-fibers)

| Problem | Contribution | Verification |
|---|---|---|
| [m693](../m693/README.md) | Ch. 35 P5. Exact maximal light-map class for the five lifting equivalences: confluence over arcs (equivalently over locally connected subcontinua in compact metric spaces). Direct shrinking-component proof; Charatonik–Krupski credited. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940); full written topology. |
| [m694](../m694/README.md) | Ch. 35 P6. Pointed dendrite lifts characterize the same maximal class; necessity uses arcs, sufficiency reduces to a light open restriction. Full written reconstruction. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940); full written topology. |

### [Extending arc dynamics by a retraction](../../PROOF-TOOLS.md#extending-arc-dynamics-by-a-retraction)

| Problem | Contribution | Verification |
|---|---|---|
| [m699](../m699/README.md) | Structural characterization in ZFC for the printed Omega(f)=P(f) definition: no nondegenerate dendrite, singleton only if permitted. The classical Collas–Klein interval odometer transfers along an arc retraction. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599); written dynamics and topology. |
| [m701](../m701/README.md) | Negative in ZFC: the classical Collas–Klein affine Cantor odometer on an arc has countable P(f) and continuum-sized Omega(f). Explicit digit and gap proof. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599); written dynamics and topology. |

### [Recovering a finite branch skeleton from maps in both directions](../../PROOF-TOOLS.md#recovering-a-finite-branch-skeleton-from-maps-in-both-directions)

| Problem | Contribution | Verification |
|---|---|---|
| [m704](../m704/README.md) | Ch. 35 P16. A dendrite is monotonically isolated iff its branch set is finite. Direct finite branch-skeleton reconstruction; infinite direction is Theorem 8.1 of Martínez-de-la-Vega–Mouron (2016), credited. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49332110056); finite direction written, infinite direction published. |
| [m705](../m705/README.md) | Ch. 35 Conjecture 3.7. Affirmative in ZFC: finite branch points characterize monotone isolation. Same proof as m704, distinct printed marginal, not an independent theorem. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49332110056); finite direction written, infinite direction published. |

### [Recovering continuous maps from finite tables](../../PROOF-TOOLS.md#recovering-continuous-maps-from-finite-tables)

| Problem | Contribution | Verification |
|---|---|---|
| [m709](../m709/README.md) | Ch. 35 Problem 20. Contractions characterized by finite distance graphs with two prescribed boundary layers. | [See proof and verification scope](../m709/README.md) |
| [m716](../m716/README.md) | Ch. 35 Problem 26. Hereditary contractibility characterized by stacks over Cauchy sequences of connected samples. | [See proof and verification scope](../m716/README.md) |
| [m722](../m722/README.md) | Ch. 35 Problem 30. Deformation retractions characterized by finite subset stacks with fixed singleton columns. | [See proof and verification scope](../m722/README.md) |
| [m723](../m723/README.md) | Ch. 35 Problem 31. Hyperspace retractions characterized by finite subset colorings with prescribed singleton values. | [See proof and verification scope](../m723/README.md) |
| [m725](../m725/README.md) | Ch. 35 Problem 33. Metric continua admitting a mean characterized by full cliques on unordered pairs. | [See proof and verification scope](../m725/README.md) |
| [m726](../m726/README.md) | Ch. 35 Problem 33. Dendroid case of the unordered-pair clique criterion, with unrestricted output vertices. | [See proof and verification scope](../m726/README.md) |
| [m732](../m732/README.md) | Ch. 35 Problem 38. The same clique criterion for smooth dendroids, without internality or associativity. | [See proof and verification scope](../m732/README.md) |
| [m735](../m735/README.md) | Ch. 35 Problem 40. Selectible dendroids characterized by controlled vertex choices on proximity-connected subsets. | [See proof and verification scope](../m735/README.md) |
| [m736](../m736/README.md) | Ch. 35 Problem 40. Fan case of the internal finite selection criterion. | [See proof and verification scope](../m736/README.md) |
| [m751](../m751/README.md) | Ch. 36 Problem 3.6. Three orbits for a ray compactification iff the remainder is nondegenerate and passes marked matching. | [See proof and verification scope](../m751/README.md) |
| [m753](../m753/README.md) | Ch. 36 Problem 3.8. Unique-cut two-orbit continua characterized by a cut, a noncut and a simultaneous matching test. | [See proof and verification scope](../m753/README.md) |
| [m754](../m754/README.md) | Ch. 36 Problem 3.9. Pointed 2-homogeneity characterized by two simultaneous marks on finite nets. | [See proof and verification scope](../m754/README.md) |
| [m773](../m773/README.md) | Ch. 36 Problem 5.11. Two orbits on full, component-bounded and finite hyperspaces characterized by finite matching tests. | [See proof and verification scope](../m773/README.md) |
| [m774](../m774/README.md) | Ch. 36 Problem 5.11. Exactly m orbits for each m > 1 characterized by lower and upper matching tests on hyperspace codes. | [See proof and verification scope](../m774/README.md) |

### [Making an arc unavoidable by a cut that respects the quotient](../../PROOF-TOOLS.md#making-an-arc-unavoidable-by-a-cut-that-respects-the-quotient)

| Problem | Contribution | Verification |
|---|---|---|
| [m747](../m747/README.md) | Affirmative in ZFC: a closed folded interval-label quotient has a non-Borel endpoint transversal; saturated cuts verify hereditary unicoherence. Nikiel–Tymchatyn (1991), Example 5, credited. Complete written reconstruction; four shared Lean kernels and independent detector replay. | [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49324494279); written topology and descriptive-set theory. |
| [m750](../m750/README.md) | Negative in ZFC: alternating vanishing folds over dense label sets give disjoint closed shore subsets whose union is not shore. Bobok–Marciňa–Pyrih–Vejnar (2014), Example 14, credited. Complete written reconstruction; shared audited cut kernels. | [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49324494279); written quotient and shore arguments. |

### [Detecting orbit classes using invariant subsets](../../PROOF-TOOLS.md#detecting-orbit-classes-using-invariant-subsets)

| Problem | Contribution | Verification |
|---|---|---|
| [m756](../m756/README.md) | Ch. 36 P3.13. Affirmative in ZFC: an indecomposable circle-like continuum has exactly two orbits. Credited Pyrih–Vejnar cyclic pseudo-arc-block reconstruction with atomic fibre recovery and compatible rotations. | [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49336672419); complete written reconstruction. |
| [m758](../m758/README.md) | Ch. 36 Problem 3.18. Cut-free two-orbit finite graphs classified by vertex and unoriented edge transitivity after reduction. | [See proof and verification scope](../m758/README.md) |
| [m763](../m763/README.md) | Ch. 36 Problem 4.17. Twice-coned nonsimply connected manifold homology spheres have two-orbit cones. | [See proof and verification scope](../m763/README.md) |
| [m764](../m764/README.md) | Ch. 36 Problem 4.18. Suspensions of closed connected manifolds with intermediate mod-two homology have exactly two orbits. | [See proof and verification scope](../m764/README.md) |

### [Finite obstructions to factorization and descent](../../PROOF-TOOLS.md#finite-obstructions-to-factorization-and-descent)

| Problem | Contribution | Verification |
|---|---|---|
| [m821](../m821/README.md) | Negative in ZFC: a seven-point triquotient map onto five points has no nontrivial elementary first factor, even under continuous transfinite inverse-limit composition. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49411754654); complete written proof. |
| [m831](../m831/README.md) | Exact PrTop effective-descent criterion by closed-slice gluing on one fixed Stone space, with a counterexample to lifting alone. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49411754654); complete written proof. |

### [Replacing a fiber test by a finite union](../../PROOF-TOOLS.md#replacing-a-fiber-test-by-a-finite-union)

| Problem | Contribution | Verification |
|---|---|---|
| [m822](../m822/README.md) | Intrinsic effective descent criterion via two successive open-cover captures. | [Generic capture kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836); written Conv identification and corollaries. |
| [m823](../m823/README.md) | Exact open-lattice assignment criterion with canonical U#=int K₁(U). | [Generic capture kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836); written Conv identification and corollaries. |
| [m825](../m825/README.md) | All finite and omega surjectivity classes via original-topology capture; pullback stability, strictness, sequential obstruction. | [Generic capture kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836); written Conv identification and corollaries. |

### [Distinguishing ultrafilters by a set and its complement](../../PROOF-TOOLS.md#distinguishing-ultrafilters-by-a-set-and-its-complement)

| Problem | Contribution | Verification |
|---|---|---|
| [m824](../m824/README.md) — Ch. 39 | Intrinsic cut-closure criterion for domains where discrete fibrations are local homeomorphisms. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709); written topology and constructions. | [See proof and verification scope](../m824/README.md) |
| [m827](../m827/README.md) — Ch. 39 | Negative in ZFC: a U-3-surjection fails effective descent by losing a prescribed joint ultrafilter. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709); written topology and constructions. | [See proof and verification scope](../m827/README.md) |
| [m828](../m828/README.md) — Ch. 39 | Literal question negative; effective descent is the largest pullback-stable subclass, detected by zero-dimensional Hausdorff changes of base. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709); written topology and constructions. | [See proof and verification scope](../m828/README.md) |
| [m829](../m829/README.md) — Ch. 39 | Negative in ZFC: a countable zero-dimensional discrete fibration with discrete-fibration Conv image need not be a local homeomorphism. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709); written topology and constructions. | [See proof and verification scope](../m829/README.md) |

### [Restricting a witness to open charts and testing a numerical threshold](../../PROOF-TOOLS.md#restricting-a-witness-to-open-charts-and-testing-a-numerical-threshold)

| Problem | Contribution | Verification |
|---|---|---|
| [m830](../m830/README.md) | Exact effective étale descent criteria for arbitrary spaces: bounded open kernel-pair atlases and open-presentation tests for literal monadicity. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416173040); complete written proof. |
| [m832](../m832/README.md) | Exact exponentiability criterion in App for objects and arbitrary morphisms via a single dependent half-line probe and active numerical thresholds. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416173040); complete written proof. |
| [m833](../m833/README.md) | Exact effective descent criterion in App by approximate weighted joint two-edge ultrafilter lifting. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416173040); complete written proof. |

### [Moving along suspension roofs with the same return dynamics](../../PROOF-TOOLS.md#moving-along-suspension-roofs-with-the-same-return-dynamics)

| Problem | Contribution | Verification |
|---|---|---|
| [m1060](../m1060/README.md) | Ch. 46 Q7. Affirmative in ZFC for changes of the two prototile lengths: all Sturmian tiling flows of the same irrational slope are linearly equivalent, by continuous real-intercept recovery and an explicit suspension conjugacy. | [Five audited declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210839124); written Sturmian recovery and eigenfunction bridge. |
| [m1063](../m1063/README.md) | Ch. 46 Q10. Negative in ZFC: every Sturmian tiling flow has a nonconstant continuous circle eigenfunction, via conjugacy to a constant-roof suspension. | [Five audited declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210839124); written Sturmian recovery and eigenfunction bridge. |

### [Using a finite sign test inside a compact space](../../PROOF-TOOLS.md#using-a-finite-sign-test-inside-a-compact-space)

| Problem | Contribution | Verification |
|---|---|---|
| [m1159](../m1159/README.md) | Ch. 52 Q10(b). Independent relative to ZFC: ncs < gr in the random model, equality under CH. Direct general compact random-sign bound cov(N) ≤ gr. | [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49203743056); Four audited algebraic and dense-recovery lemmas; written probability and forcing proof. Sobota–Zdomskyy random-sign method and Dow–Fremlin construction credited. |
| [m1160](../m1160/README.md) | Ch. 52 Q10(c). Independent relative to ZFC: p < gr in the random model, equality under CH. Shared direct general compact random-sign proof. | [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49203743056); Same proof and audit as m1159; distinct book clause, no historical priority claim. |

### [Encoding disjoint closed sets with two closed sets](../../PROOF-TOOLS.md#encoding-disjoint-closed-sets-with-two-closed-sets)

| Problem | Contribution | Verification |
|---|---|---|
| [m1345](../m1345/README.md) | Affirmative: all finite weak m-C classes and w-infinity-C coincide with wid on normal spaces; binary decoding. Fedorchuk–Osipov (2008) credited. | [Seven shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written global proof. |
| [m1348](../m1348/README.md) | Affirmative: delete the countably many closed collisions to obtain a G_delta hull, then restrict the weak refinements and normal separations. | [Seven shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written global proof. |
| [m1350](../m1350/README.md) | Affirmative: finite-dimensional collectionwise normal spaces are weak C-spaces by binary decoding of discrete closed systems. | [Seven shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written global proof. |
| [m1367](../m1367/README.md) | Affirmative: all weak transfinite dimensions coincide; compression preserves essential trees and is injective on each essential family. Fedorchuk–Osipov credited. | [Seven shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written global proof. |
| [m1368](../m1368/README.md) | Negative: dim_w2 = dim_w∞, by the same rank-preserving compression. Fedorchuk–Osipov credited. | [Seven shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226); written global proof. |

### [Turning a fourth-power example into a square counterexample](../../PROOF-TOOLS.md#turning-a-fourth-power-example-into-a-square-counterexample)

| Problem | Contribution | Verification |
|---|---|---|
| [m1359](../m1359/README.md) | Negative in ZFC for all four clauses and every indicated class P: two successive squares detect failure of hereditary and strongly hereditary non-P. Levin (1995, 2013) and the chapter's Theorem 3 credited. | [Shared square amplification audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49444659902); written proof. |
| [m1361](../m1361/README.md) | Negative in ZFC for all four clauses: a closed one-dimensional subset of the triple product obstructs one of two successive squares. Levin (2013) credited. | [Shared square amplification audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49444659902); written proof. |

### [Forcing an exceptional fiber by crossing a height](../../PROOF-TOOLS.md#forcing-an-exceptional-fiber-by-crossing-a-height)

| Problem | Contribution | Verification |
|---|---|---|
| [m1360](../m1360/README.md) | Negative in ZFC simultaneously for the indicated classes: a compact metric singular-height resolution is hereditarily non-P but contains a one-dimensional P-subspace. TBE, Rubin–Levin and Erdos dimension inputs credited. | [Four shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49445957305); written global proof. |
| [m1363](../m1363/README.md) | Negative in ZFC: the same compact metric resolution contains a one-dimensional subspace but every positive-dimensional compact subspace is strongly infinite-dimensional. TBE and classical inputs credited. | [Four shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49445957305); written global proof. |

### [Deleting lower-rank boundaries](../../PROOF-TOOLS.md#deleting-lower-rank-boundaries)

| Problem | Contribution | Verification |
|---|---|---|
| [m1371](../m1371/README.md) | Affirmative for nonempty compact metric spaces: dim_infty X ≤ Ind X, via Fedorchuk (2008), Theorem 2.15, countable boundary recovery, and the chapter's Theorem 9. | [Three shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341); written proof using external theorem. |
| [m1372](../m1372/README.md) | Affirmative for every integer m≥3, not just some m: dim_m X ≤ Ind X for nonempty compact metric spaces, by the same credited transfer. | [Three shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341); written proof using external theorem. |
| [m1373](../m1373/README.md) | Affirmative: Ind_m X = Ind_(m+1) X for all m, including the undefined rank convention, via Fedorchuk (2008) and countable boundary recovery. | [Three shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341); written proof using external theorem. |
| [m1374](../m1374/README.md) | Affirmative: Ind X = Ind_infty X for all compact metrizable spaces, in the extended ordinal order. Fedorchuk (2008), Theorem 2.15, credited. | [Three shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341); written proof using external theorem. |

### [Excluding compact witnesses by closing discrete subsets](../../PROOF-TOOLS.md#excluding-compact-witnesses-by-closing-discrete-subsets)

| Problem | Contribution | Verification |
|---|---|---|
| [m1411](../m1411/README.md) | Negative in ZFC for both AM and AD, one countable abelian group; credited van Douwen input | [Four Lean declarations, replay job](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49148434213/job/151189468772) |
| [m1414](../m1414/README.md) | Negative in ZFC; transfer from van Douwen (1993), no priority claim | [Five Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49146958913) |

### [Finding failure of openness with a finite observation](../../PROOF-TOOLS.md#finding-failure-of-openness-with-a-finite-observation)

| Problem | Contribution | Verification |
|---|---|---|
| [m1422](../m1422/README.md) | Negative in ZFC: the normal bicommutative marked-compact-set functor fails openness on a discrete 3-to-2 surjection. TBE-OP-0587 credited. | [Six shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49452094993); written global argument. |
| [m1423](../m1423/README.md) | Negative even for open normal functors: the idempotent-measure functor fails open-bicommutativity on a two-by-two product; Zarichnyi (2010), Example 5.1, credited. | [Six shared declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49452094993); written global argument. |

### [Recovering opens with two-point observers and forcing fiber symmetry](../../PROOF-TOOLS.md#recovering-opens-with-two-point-observers-and-forcing-fiber-symmetry)

| Problem | Contribution | Verification |
|---|---|---|
| [m1433](../m1433/README.md) | Affirmative: every semispectral space admits an S-ification via the prime filters of its ICO lattice. Echi–Abdallahi (2011) and TBE-OP-4110 credited. | [Five auxiliary declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49457326474); written proof. |
| [m1434](../m1434/README.md) | Exact criterion: JS-ifiable iff the T0 identification is compact Jacobson; the soberification is the reflection. Bouacida et al. (2003), Ayache–Echi (2005) and TBE-OP-4546 credited. | [Five auxiliary declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49457326474); written proof. |
| [m1435](../m1435/README.md) | Exact criterion: the ICO-profile space is TD and its basic ICO opens are compact. Necessity follows from a cofinite-fiber symmetry obstruction forcing the universal arrow to be surjective. Echi (2000) credited. | [Five auxiliary declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49457326474); written proof. |

### [Changing Hausdorff dimension while transporting ambient properties](../../PROOF-TOOLS.md#changing-hausdorff-dimension-while-transporting-ambient-properties)

| Problem | Contribution | Verification |
|---|---|---|
| [m1452](../m1452/README.md) | Affirmative in ZFC; every rigid ambient class in R³ realizes all dimensions in [1,3]. Credited geometric-topology inputs; no priority claim. | [Shared five-lemma Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49165365677) |
| [m1453](../m1453/README.md) | Exact global dimension spectrum: below 1 excludes rigidity; every s in [1,3] occurs both rigidly and nonrigidly, even among wild sets. Credited geometric-topology inputs; no priority claim. | [Shared five-lemma Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49165365677) |
| [m1454](../m1454/README.md) | Affirmative in ZFC; minimum 1 in R³, attained by ambient realization. Credited geometric-topology inputs; no priority claim. | [Shared five-lemma Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49165365677) |
| [m1455](../m1455/README.md) | Affirmative in ZFC; genus-one and genus-two examples both have ambient images of dimension 1. Credited geometric-topology inputs; no priority claim. | [Shared five-lemma Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49165365677) |
| [m1456](../m1456/README.md) | Exact global spectrum for each realized genus in R³: [0,3] for genus zero, [1,3] for positive genus, including infinite genus. Credited geometric-topology inputs; no priority claim. | [Shared five-lemma Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49165365677) |

### [Recovering numerical compactness bounds from finite vector tests](../../PROOF-TOOLS.md#recovering-numerical-compactness-bounds-from-finite-vector-tests)

| Problem | Contribution | Verification |
|---|---|---|
| [m1198](../m1198/README.md) | Ch. 53 Problem 7(l). Internal cardinal invariant for locally convex spaces: finite-vector tests on pointwise bounded, pointwise closed families of continuous linear forms recover compact tightness. | [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49203801046); Written compact-layer and free-sequence proof, with three finite-observation Lean lemmas. Tkachuk (1985) and Okunev (2002) credited. Internal means defined in terms of E, its linear structure and topology, allowing quantification over continuous linear forms. |
| [m1199](../m1199/README.md) | Ch. 53 Problem 8(w). The same intrinsic finite-vector-test invariant works for weak linear topological spaces. | [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49203801046); Shared m1198 proof. The invariant uses the continuous linear forms generating the weak topology; no claim for arbitrary topological homeomorphisms. |

### [Factoring a continuous linear functional through finitely many evaluations](../../PROOF-TOOLS.md#factoring-a-continuous-linear-functional-through-finitely-many-evaluations)

| Problem | Contribution | Verification |
|---|---|---|
| [m1201](../m1201/README.md) | Ch. 53 Problem 9(l). Intrinsic locally convex linear criterion via countable compact sequential dual layers. Tkachuk (1985) credited; written dual reconstruction and four sequential-space Mathlib lemmas audited 49416615122. | [Four shared topological declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416615122); global proof written. |
| [m1202](../m1202/README.md) | Ch. 53 Problem 9(w). Intrinsic weak linear criterion via countable compact sequential dual layers. Tkachuk (1985) credited; written dual reconstruction and four sequential-space Mathlib lemmas audited 49416615122. | [Four shared topological declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416615122); global proof written. |

### [Controlling oscillation from interval endpoints](../../PROOF-TOOLS.md#controlling-oscillation-from-interval-endpoints)

| Problem | Contribution | Verification |
|---|---|---|
| [m1216](../m1216/README.md) | Negative: metacompact Cp([0,omega1]) is not Lindelof. | [Shared endpoint and shrinking kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written topology, prior result credited. |
| [m1218](../m1218/README.md) | Negative: the same function space is not realcompact, via countable-coordinate dependence. | [Shared endpoint and shrinking kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written topology, prior result credited. |
| [m1219](../m1219/README.md) | Negative: metacompact Cp([0,omega1]) with domain of uncountable tightness. | [Shared endpoint and shrinking kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written topology, prior result credited. |
| [m1226](../m1226/README.md) | Negative even for a compact domain: ordinal Cp is metacompact, not Lindelof. | [Shared endpoint and shrinking kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written topology, prior result credited. |
| [m1227](../m1227/README.md) | Negative even for a compact domain: the ordinal has uncountable tightness. | [Shared endpoint and shrinking kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written topology, prior result credited. |
| [m1233](../m1233/README.md) | Affirmative: finite endpoint recovery upgrades sigma-metacompactness of Cp([0,omega1]) to metacompactness. | [Shared endpoint and shrinking kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written topology, prior result credited. |
| [m1235](../m1235/README.md) | Affirmative: the ordinal embeds by identity into a space with metacompact Cp. | [Shared endpoint and shrinking kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580); written topology, prior result credited. |

### [Keeping only sensitive coordinates](../../PROOF-TOOLS.md#keeping-only-sensitive-coordinates)

| Problem | Contribution | Verification |
|---|---|---|
| [m1225](../m1225/README.md) | Affirmative in ZFC: every Tychonoff space embeds in a dyadic cube whose Cp is metacompact. | [Six shared finite-support declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49417063475); written topology; published antecedents credited. |
| [m1228](../m1228/README.md) | Negative in ZFC: a dyadic cube contains a closed copy of beta(omega_1 discrete), whose Cp is not metacompact by Dow–Junnila–Pelant (1997). | [Six shared finite-support declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49417063475); written topology; published antecedents credited. |
| [m1232](../m1232/README.md) | Negative in ZFC: the nonmetrizable Cantor cube 2^omega_1 has metacompact Cp. | [Six shared finite-support declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49417063475); written topology; published antecedents credited. |

### [Preserving a finite cover under perturbation and measuring distance to a prefix](../../PROOF-TOOLS.md#preserving-a-finite-cover-under-perturbation-and-measuring-distance-to-a-prefix)

| Problem | Contribution | Verification |
|---|---|---|
| [m1301](../m1301/README.md) | Exact Borel rank: D_n={dim X≤n} in GH is G_delta but not F_sigma for every finite n≥0. Written finite-cover stability and Baire proof; shared Lean metric audit 49429763261. | [Five metric declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49429763261); written global proof. |
| [m1310](../m1310/README.md) | Negative to a universal Borel-type classification: for every n≥1 an explicit Polish space has a non-Borel dimension≥n family in its Wijsman hyperspace, via continuous ill-founded-tree reduction. Pol–Pol (2018) and Debs–Saint Raymond credited; written proof and shared metric audit 49429763261. | [Five metric declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49429763261); written global proof. |

### [Using compact uniform control and countable oscillation regions](../../PROOF-TOOLS.md#using-compact-uniform-control-and-countable-oscillation-regions)

| Problem | Contribution | Verification |
|---|---|---|
| [m1463](../m1463/README.md) | Affirmative in ZFC: compact uniform slices and countably many open oscillation regions give a sigma-locally finite base. Three Lean kernels and one focused independent detector replay (49166130578). | [Three kernels and one focused replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166130578); compact uniformization written. |
| [m1464](../m1464/README.md) | Exact intrinsic iff criterion using a countable family of local oscillation tests on bounded continuous functions; reconstruct a closed subspace of a compact cube times a second-countable index space. | [Three Lean kernels and automatic detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49167430213); topological proof written. |

### [Using chromatic number and parity to control edge composition](../../PROOF-TOOLS.md#using-chromatic-number-and-parity-to-control-edge-composition)

| Problem | Contribution | Verification |
|---|---|---|
| [m1499](../m1499/README.md) | Negative in ZFC on a countable set: high-girth chromatic graph edges force a strictly finer nondiscrete join for a maximal preorder-omitting quasi-uniformity. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49424039280); complete written proof. |
| [m1500](../m1500/README.md) | Negative in ZFC: short even walks force a strictly finer uniformity below the infimum of all quasi-uniform anti-atoms; the interval has only uniformities. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49424039280); complete written proof. |

### [Realizing each binary sequence inside a compact fiber](../../PROOF-TOOLS.md#realizing-each-binary-sequence-inside-a-compact-fiber)

| Problem | Contribution | Verification |
|---|---|---|
| [m1510](../m1510/README.md) | Affirmative in ZFC: finite binary observation recovery in compact fibres gives a continuous surjective factor over the interval. | [Shared two-declaration Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637); classical splitting and decoder inputs in written proof. |
| [m1511](../m1511/README.md) | Affirmative in ZFC: a uniformly convergent binary series gives a continuous function surjective on every compact perfect fibre. | [Shared two-declaration Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637); classical splitting and decoder inputs in written proof. |

### [Recovering bounded-exponent groups from cardinal rank tables](../../PROOF-TOOLS.md#recovering-bounded-exponent-groups-from-cardinal-rank-tables)

| Problem | Contribution | Verification |
|---|---|---|
| [m864](../m864/README.md) | Sufficient conditions in ZFC: one group is compact abelian of finite exponent and its cardinal rank table is uniquely recoverable from the abstract ranks and the weight; this includes the metrizable case. Also, a strongly complete profinite group has the required rigidity, including nonabelian examples by Nikolov–Segal. | [Two decoding declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49476702709); written group theory. |
| [m865](../m865/README.md) | Sufficient conditions in ZFC: compact metrizable abelian groups of finite exponent; exact rigidity criterion throughout the compact bounded-exponent class by algebraic rank table and maximum weight, with a cardinal-collision obstruction. | [Two decoding declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49476702709); written group theory. |

### [Recovering character topologies through annihilators and restricted kernels](../../PROOF-TOOLS.md#recovering-character-topologies-through-annihilators-and-restricted-kernels)

| Problem | Contribution | Verification |
|---|---|---|
| [m839](../m839/README.md) | Exact algebraic characterization of Hausdorff totally bounded group topologizability by separating normalized positive-definite difference kernels of finite Gram rank (equivalently finite-rank positive forms on the complex group algebra). | [Written proof](../../research/ProofToolsCommon/ROUND-9.md); credited classical criterion, no new Lean audit. |
| [m844](../m844/README.md) | Every abstract Abelian group admits a Hausdorff totally bounded group topology. Explicit cyclic-character extension and evaluation embedding; the book's Discussion 2.3(a) and the classical divisible-group theorem are credited. | [Written proof](../../research/ProofToolsCommon/ROUND-3.md); no new Lean audit. |
| [m846](../m846/README.md) | Exact ZFC criterion: every homomorphism A → T is evaluation at an element of G. | [Shared six-declaration kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540); full written deduction. |
| [m847](../m847/README.md) | Exact ZFC criterion: for each countable D≤G, every homomorphism A/B_D → T is an evaluation, where B_D annihilates D. | [Shared six-declaration kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540); full written deduction. |
| [m848](../m848/README.md) | Exact criterion: every injective sequence admits one free ultrafilter whose simultaneous character limits are evaluation at a point of G. Classical ultrafilter and Comfort–Ross inputs credited. | [Written proof](../../research/ProofToolsCommon/ROUND-3.md); no new Lean audit. |
| [m858](../m858/README.md) | Negative in ZFC: a common free ultrafilter would preserve countable compactness in every product, contradicting the 2021 ZFC two-group counterexample of Hrusak–van Mill–Ramos-Garcia–Shelah. | [Written proof](../../research/ProofToolsCommon/ROUND-6.md); credited theorem, no new Lean audit. |
| [m849](../m849/README.md) | Exact ZFC criterion: every homomorphism B → T on a countable subgroup B≤A is the restriction of an evaluation. Published h-embeddedness criterion credited; explicit cylinder recovery. | [Shared six-declaration kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540); full written deduction. |
| [m851](../m851/README.md) | Exact ZFC criterion: A and B belong to the same orbit under the pullback action of Aut(G). | [Shared six-declaration kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540); full written deduction. |
| [m868](../m868/README.md) | Exact ZFC criterion: every kernel B with A/B nonzero cyclic of prime-power order or a Prüfer p-group is realized as an evaluation kernel. | [Shared six-declaration kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540); full written deduction. |

### [Recovering uniform witnesses from conjugation-invariant neighborhoods](../../PROOF-TOOLS.md#recovering-uniform-witnesses-from-conjugation-invariant-neighborhoods)

| Problem | Contribution | Verification |
|---|---|---|
| [m811](../m811/README.md) | Yes: boundedness is unnecessary for an FSIN group to be SIN. Credited transfer. | [Four scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941); external theorem not formalized. |
| [m814](../m814/README.md) | Yes: left uniformly discrete subsets of FSIN groups are right uniformly discrete. Credited transfer. | [Four scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941); external theorem not formalized. |
| [m816](../m816/README.md) | Yes: the extra precompactness hypothesis is unnecessary for FSIN implies SIN. Credited transfer. | [Four scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941); external theorem not formalized. |
| [m817](../m817/README.md) | Yes: every FSIN group embeds into a product of metrizable groups, even SIN factors. Credited transfer. | [Four scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941); external theorem not formalized. |
| [m818](../m818/README.md) | Yes: the assumed product embedding is unnecessary for FSIN implies SIN. Credited transfer. | [Four scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941); external theorem not formalized. |

### [Recovering atomic supports and separating tail patterns](../../PROOF-TOOLS.md#recovering-atomic-supports-and-separating-tail-patterns)

| Problem | Contribution | Verification |
|---|---|---|
| [m966](../m966/README.md) | Negative in ZFC: recover coordinate atoms from a quartic identity and distinguish two weak-null sphere sequences by an invariant observer. Alternative proof; Pestov, Ibarlucía–Megrelishvili and Topology by Example credited. | [Three algebraic declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358); written Banach-space and compactification proof. |
| [m972](../m972/README.md) | Negative for both actions, for every stated exponent: tail transpositions defeat equivariant normality; Banach–Lamperti and earlier direct Hilbert/ℓ⁴ proofs credited. | [Shared algebraic kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358); written general-exponent transfer. |

### [Calibrating and completing free groups with two-letter differences](../../PROOF-TOOLS.md#calibrating-and-completing-free-groups-with-two-letter-differences)

| Problem | Result | Verification |
|---|---|---|
| [m1545](../m1545/README.md) | Complete possible-spectrum classification for ordinary completed Graev metrics: the full nonnegative ray or an additive submonoid with zero isolated. Uses the book's finite-stage spectrum fact; calibrated small-pair argument also works for free abelian groups. | [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49583756998) |
| [m1546](../m1546/README.md) | Explicit summable conjugated-pair codes for free and free abelian Graev completions, with finite matching distance estimates, equality criterion, product, and inverse; no unique normal form claimed. | [Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49583756998) |

### [Recovering free-group retractions by pair cancellation and parity](../../PROOF-TOOLS.md#recovering-free-group-retractions-by-pair-cancellation-and-parity)

| Problem | Contribution | Verification |
|---|---|---|
| [m1552](../m1552/README.md) | Affirmative in ZFC: the assumed Mal'tsev homomorphism forces five-variable heap associativity; choosing a basepoint recovers a group on X. | [Shared scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880); complete written proof. |
| [m1555](../m1555/README.md) | Affirmative in ZFC: a one-bit semidirect product implements the alternating-sign retraction continuously on all odd words. | [Shared scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880); complete written proof. |
| [m1556](../m1556/README.md) | Affirmative in ZFC for all three clauses: translation recovers a subgroup from an M-closed set; the parity retraction transfers M-retrality to ordinary retrality. | [Shared scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880); complete written proof. |
| [m1557](../m1557/README.md) | Affirmative in ZFC: discrete branch-cut homomorphisms control the canonical retraction at arbitrary word lengths; also follows from m1558 and the classical Boolean retraction. | [Shared scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880); complete written proof. |
| [m1558](../m1558/README.md) | Affirmative for every n in ZFC: prefix-suffix parity cancellation and a finite ordered quotient of the selected branch establish equality of the two specified retractions at all odd lengths. | [Shared scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880); complete written proof. |
| [m1562](../m1562/README.md) | Necessary-and-sufficient finite-configuration characterization of Abelian and Boolean retracts using symmetry, cancellation and local pair budgets. For compact spaces the budget is replaced by continuity at each finite arity. | [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49592476683); written topological characterization. |

### [Recovering hyperspace fixed points from small tree retractions](../../PROOF-TOOLS.md#recovering-hyperspace-fixed-points-from-small-tree-retractions)

| Problem | Contribution | Verification |
|---|---|---|
| [m688](../m688/README.md) | Affirmative: Cauty's internal tree retraction with displacement less than epsilon/3 has every fibre of diameter at most 2epsilon/3. Complete credited deduction translating the two epsilon-retraction definitions. | [Written proof](../../research/ProofToolsCommon/ROUND-8.md); no new Lean audit. |
| [m717](../m717/README.md) | Ch. 35 Problem 27(a). Affirmative: small tree retractions recover fixed points in C(X). | [Written proof, credited inputs](../../research/ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md); no new Lean audit |
| [m718](../m718/README.md) | Ch. 35 Problem 27(b). Affirmative: small tree retractions recover fixed points in 2^X. | [Written proof, credited inputs](../../research/ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md); no new Lean audit |
| [m719](../m719/README.md) | Ch. 35 Problem 27(c). Affirmative for every n≥1: small tree retractions recover fixed points in F_n(X). | [Written proof, credited inputs](../../research/ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md); no new Lean audit |


### [Recovering rooted arc selections and contractions by a scalar height](../../PROOF-TOOLS.md#recovering-rooted-arc-selections-and-contractions-by-a-scalar-height)

| Problem | Contribution | Verification |
|---|---|---|
| [m733](../m733/README.md) | Ch. 35 Problem 39(a). Negative: scalar height gives a rigid continuous selection on the credited smooth dendroid without a mean. | [Written proof, credited inputs](../../research/ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md); no new Lean audit |
| [m734](../m734/README.md) | Ch. 35 Problem 39(b). Negative: scalar height contracts every subcontinuum of the credited smooth dendroid without a mean. | [Written proof, credited inputs](../../research/ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md); no new Lean audit |


### [Transporting compact closure through a map](../../PROOF-TOOLS.md#transporting-compact-closure-through-a-map)

| Problem | Contribution | Verification |
|---|---|---|
| [P1012](../P1012/README.md) | An ordinal counterexample: WAC does not imply AC | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48410176338) |
| [m854](../m854/README.md) | Sufficient condition for all Omega, CC and TB: pull back the countable-support subgroup of an uncountable product along an open continuous epimorphism; the resulting proper dense subgroup is countably closed. No compact-kernel assumption. | [Written proof](../../research/ProofToolsCommon/ROUND-4.md); no new Lean audit. |
| [m855](../m855/README.md) | A proper dense countably closed finite-index normal subgroup gives strict refinements preserving Omega, CC and TB; explicit ZFC constant-tail examples, even nonabelian. | [Written proof](../../research/ProofToolsCommon/ROUND-5.md); no new Lean audit. |
| [m856](../m856/README.md) | Intermediate groups strictly containing a countable-support subgroup of a compact product have proper dense witnesses in Omega, CC, P and TB; compact target impossible. | [Written proof](../../research/ProofToolsCommon/ROUND-5.md); no new Lean audit. |
| [m857](../m857/README.md) | Exact graph tests for compact-like refinements, necessary source-class obstruction and explicit sufficient constant-tail factor conditions for Omega, CC, P and TB. Compact strict refinement impossible. | [Written proof](../../research/ProofToolsCommon/ROUND-5.md); no new Lean audit. |

### [Preserving uniform displacement by finite distance profiles](../../PROOF-TOOLS.md#preserving-uniform-displacement-by-finite-distance-profiles)

| Problem | Contribution | Verification |
|---|---|---|
| [m1007](../m1007/README.md) | Affirmative in ZFC: arbitrarily small nonidentity involutions of the Urysohn sphere give a nondiscrete uniform topology. | [Written proof](../../research/ProofToolsCommon/ROUND-14.md); credited inputs, no new Lean audit. |
| [m1008](../m1008/README.md) | Negative in ZFC (written proof): arbitrarily small uniform isometries of the Urysohn sphere have no m-th root for any integer m>=2, by a bounded-displacement orbit amalgam preserving an intrinsically recognizable integer shift. | [Written proof](../../research/ProofToolsCommon/ROUND-15.md); credited adaptation, no new Lean audit. |
| [m1009](../m1009/README.md) | Negative in ZFC: every uniform identity neighborhood contains a nontrivial two-element subgroup, by extending distance profiles without increasing displacement. | [Written proof](../../research/ProofToolsCommon/ROUND-14.md); credited inputs, no new Lean audit. |
| [m1010](../m1010/README.md) | Negative in ZFC: the uniform isometry group has arbitrarily small nontrivial subgroups, whereas Banach–Lie groups have the no-small-subgroups property. | [Written proof](../../research/ProofToolsCommon/ROUND-14.md); credited inputs, no new Lean audit. |

### Tools with one indexed application


| Problem | Contribution | Verification | Proof tool |
|---|---|---|---|
| [m1028](../m1028/README.md) — Ch. 44 Q30 | Explicit arithmetic model on the natural numbers for the universal ultrahomogeneous metric with distances 0,1,2,3: a base-four digit test with recursion only on logarithmically smaller labels. Complete finite-type extension proof; credited classical background. | [Written proof](../../research/ProofToolsCommon/ROUND-15B.md); finite regression, no new Lean audit. | [Computing universal discrete distances from numerical codes](../../PROOF-TOOLS.md#computing-universal-discrete-distances-from-numerical-codes) |
| [m979](../m979/README.md) | Negative in ZFC: a two-letter scalar difference detects a discontinuous induced action on the ordinary free group; counterexamples for every non-locally compact metrizable acting group. | [Two scoped algebraic declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49580673413); written topological proof and generalization. | [Detecting free-group obstructions with scalar differences](../../PROOF-TOOLS.md#detecting-free-group-obstructions-with-scalar-differences) |
| [m992](../m992/README.md) | Affirmative in ZFC, even Asplund-trivial: lift double coordinate swaps to circle actions, kill a bilateral block shift, recover arbitrary block maps by one commutator, and approximate arbitrary Hilbert-cube homeomorphisms. | [Five scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49481527811); written topological proof. | [Recovering arbitrary block actions from a killed bilateral shift](../../PROOF-TOOLS.md#recovering-arbitrary-block-actions-from-a-killed-bilateral-shift) |
| [m995](../m995/README.md) | Negative in ZFC, even for a faithful two-element group action: equivariant transfer of the Avilés–Koszmider non-RN image. | [Shared scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49479983533); written topological proof. | [Adding a faithful finite action to an obstruction](../../PROOF-TOOLS.md#adding-a-faithful-finite-action-to-an-obstruction) |
| [m998](../m998/README.md) | Affirmative by countable reflection, a separated multiplication grid and binary recovery in an Asplund dual; uses the reconstructed Peng–Xie–Yang 2026 theorem. | [Shared scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49479983533); written topological proof. | [Recovering binary patterns from separated product grids](../../PROOF-TOOLS.md#recovering-binary-patterns-from-separated-product-grids) |
| [P22](../P22/README.md) | Equivalent to the existence of a Souslin tree. Project reconstruction of the published argument credited to Gruenhage. | [`P22_book`](../../research/lean-completion/P22Book.lean) — actual branch cylinders and hereditary paracompactness of the square; explicit external ordered branch model and tree/line equivalence; [clean audit, detector term replayed](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137321902/job/151154004857). | [Using minimal rectangles in a tree-like basis](../../PROOF-TOOLS.md#using-minimal-rectangles-in-a-tree-like-basis) |
| [P23 — Scott domain for irrational Sorgenfrey line](../P23/README.md) | Affirmative in ZFC by ranked split intervals; complete written construction | [Endpoint-retention core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48940947955) | [Retaining an endpoint of a nested interval](../../PROOF-TOOLS.md#retaining-an-endpoint-of-a-nested-interval) |
| [P26](../P26/README.md) | Heredity of weak perfection in GO-spaces | [Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888) | [Repairing dense tests in a convex basis](../../PROOF-TOOLS.md#repairing-dense-tests-in-a-convex-basis) |
| [P28](../P28/README.md) | ZFC classification by monotone quotients | [Reconstruction](../P28/Quotients.lean#L475) and [realization](../P28/Quotients.lean#L501) verified. Extraction of the coordinates is written. | [Recovering an ordered branch space from scalar coordinates](../../PROOF-TOOLS.md#recovering-an-ordered-branch-space-from-scalar-coordinates) |
| [P29](../P29/README.md) | Characterization of representations by countable trees | [Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732) | [Removing countable boundary exceptions in an order](../../PROOF-TOOLS.md#removing-countable-boundary-exceptions-in-an-order) |
| [P31 — Aronszajn trees](../P31/README.md) | A Souslin subtree obtained by pruning to cones with interior | [Core proof verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48450199318); correspondence with the original statement proved in writing | [Pruning tree cones that have empty interior](../../PROOF-TOOLS.md#pruning-tree-cones-that-have-empty-interior) |
| [P49 — restricted Niemytzki planes](../P49/README.md) | Property (a) iff the real boundary is a Δ-set; complete written proof in ZFC | [Seven tangent-score and recovery declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48947639865) | [Measuring membership in a tangent disk](../../PROOF-TOOLS.md#measuring-membership-in-a-tangent-disk) |
| [P65–P67](../P65-P67/README.md) | Negative via a common target ℕ ⊔ S and a target-retract proof using a published base counterexample. | Written transfer. | [Restricting a function-space argument to a retract of the target](../../PROOF-TOOLS.md#restricting-a-function-space-argument-to-a-retract-of-the-target) |
| [P68 — universal concordance detector](../P68/README.md) | Negative in ZFC: any fixed family of targets admits one simultaneous harmonic domain that fails self-concordance. [`familyCounterexample`](../P68/Detector.lean#L358). | See linked Lean theorem. | [Transporting a known obstruction along a fixed source map](../../PROOF-TOOLS.md#transporting-a-known-obstruction-along-a-fixed-source-map) |
| [P82 — compact-covering s-images](../P82-P83/P82-ESSENTIAL.md) | Affirmative in ZFC through point-countable essential covers and compact refinement | Complete written proof; [Lean core and independent review](../P82-P83/README.md) | [Replacing an open cover by finitely many essential fiber neighborhoods](../../PROOF-TOOLS.md#replacing-an-open-cover-by-finitely-many-essential-fiber-neighborhoods) |
| [Ch. 49, Question 5.3 (p. 513)](../Ch49-Q5.3/README.md) | Complete reformulation of fidelity and persistence under incomplete prototype information | [Proof materials](../Ch49-Q5.3/README.md#8-proof-materials) | [Keeping every prototype compatible with the data](../../PROOF-TOOLS.md#keeping-every-prototype-compatible-with-the-data) |
| [Ch. 49, Question 5.5 (p. 514)](../Ch49-Q5.5/README.md) | Joint data/tolerance stability, exact failure radius and effective branch certificates; sharp adaptive reconstruction example | Written proof and Lean core; [materials](../Ch49-Q5.5/README.md#appendix) | [Bounding instability by the distance to the failure set](../../PROOF-TOOLS.md#bounding-instability-by-the-distance-to-the-failure-set) |
| [P1011](../P1011/README.md) — compact inverse semigroups | (a) no; [(b)](../P1011/P1011b.md) yes, without assuming Lawson or metrizability of the maximal groups; [(c)](../P1011/P1011c-hereditary.md) no, even in the hereditary variant; [(d)](../P1011/P1011d.md) no for all six classes | Lean: [(a) and ordinary (c)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882), [(b)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48607032133), [hereditary (c)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48595673240). For [(d)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48587755082), the core is verified, and some classification steps have written proofs only. | [Counting disjoint open sets with a finite Haar bound](../../PROOF-TOOLS.md#counting-disjoint-open-sets-with-a-finite-haar-bound) |
| [m117](../m117/README.md) | C-embedding follows from the finite-subproduct and U^ω-embedding hypotheses. | [Two audited Lean estimates](../m117/WeightedCylinder.lean) · [axioms](../m117/axioms.txt); full topology proof in writing. | [Choosing a continuous truncation depth](../../PROOF-TOOLS.md#choosing-a-continuous-truncation-depth) |
| [m129](../m129/README.md) | Exact rank 4 of the double-arrow square in ZFC; all positive finite powers have rank 2^r | [Five Lean declarations and two detector replays](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49159014987) | [Recovering all points of a fiber from its approach directions](../../PROOF-TOOLS.md#recovering-all-points-of-a-fiber-from-its-approach-directions) |
| [m130](../m130/README.md) | Negative: compact LOTS of exact rank 3 with square in LΣ(≤7) | [Five Lean kernel declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49159659705); full topology proof in writing. | [Covering an uncountable square by countably many partial graphs](../../PROOF-TOOLS.md#covering-an-uncountable-square-by-countably-many-partial-graphs) |
| [m144](../m144/README.md) | Affirmative upward absoluteness via finite closed cores and well-founded trees; dense metrizability corollary | [Two Lean kernels and one focused detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49162823217); forcing argument written. | [Using a well-founded tree of finite core witnesses](../../PROOF-TOOLS.md#using-a-well-founded-tree-of-finite-core-witnesses) |
| [m172](../m172/README.md) | Negative in ZFC for countable crowded Hausdorff/regular squares; credited Lipin reconstruction | [Four audited rank declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49236974748); complete topology proof written. | [Coloring a product by parent rank](../../PROOF-TOOLS.md#coloring-a-product-by-parent-rank) |
| [m295](../m295/README.md) | Q10.4. Yes under CH. Prefix coding retains a closed non-Menger rectangle in an unbounded strong measure zero group. | [Written + Lean core](../../research/Selection-audit.md) | [Retaining a product obstruction inside a thin coded set](../../PROOF-TOOLS.md#retaining-a-product-obstruction-inside-a-thin-coded-set) |
| [m581](../m581/README.md) | Ch. 32 Problem 10. Affirmative in ZFC: the arc is the only finite graph with F_3(G) a product of two nondegenerate continua. Low-dimensional factor recognition and the multiplicative obstruction from intrinsic regular-component germs; Castañeda–Illanes, Kosiński, Rosicki and Bott credited. | [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49384792260); complete written proof with cited topology. | [Detecting a Cartesian factor with local homology](../../PROOF-TOOLS.md#detecting-a-cartesian-factor-with-local-homology) |
| [m605](../m605/README.md) | Ch. 32 Problem 34. Negative in ZFC: every lambda-dendroid has unicoherent finite symmetric products. Reconstruct finite-set inverse limits and recover intersections without surjectivity of the restricted intersection maps. Cook and Castañeda-Alvarado–Sánchez-Martínez credited. | [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49370138247); complete written proof. | [Reconstructing finite subsets from inverse-limit coordinates](../../PROOF-TOOLS.md#reconstructing-finite-subsets-from-inverse-limit-coordinates) |
| [m637](../m637/README.md) | Ch. 33 Problem 13. Under the stated conjugacy hypothesis, a countable pruned tree of rational PL homeomorphisms constructs a convergent conjugacy sequence (non-effective transfinite selection); the skew tent example disproves piecewise differentiability. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49357490345); complete written proof within stated scope. | [Using a pruned tree of approximate conjugacies](../../PROOF-TOOLS.md#using-a-pruned-tree-of-approximate-conjugacies) |
| [m664](../m664/README.md) | Ch. 34 Question 18. Negative for powers n≥2: reconstruct Illanes's counterexample by successive synchronized light pullbacks and Hausdorff recovery. | [Shared local audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49396517289); complete written topology, external review invited. | [Recovering limits from synchronized light pullbacks](../../PROOF-TOOLS.md#recovering-limits-from-synchronized-light-pullbacks) |
| [m1042](../m1042/README.md) | Negative in ZFC: explicit commuting left-right actions of BS(2,3) give a four-word-test neighborhood with no relatively compact approximation. | [Four audited core declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210096630); written group-theoretic and topological argument. | [Detecting an element invisible to all finite quotients](../../PROOF-TOOLS.md#detecting-an-element-invisible-to-all-finite-quotients) |
| [m1056](../m1056/README.md) | Affirmative in ZFC: finite Cartesian products of canonical Sturmian cut-and-project tilings give quasiperiodic hulls of explicit polyhedral shape (S¹∨S¹)^d, metrically equivalent to toral Kronecker actions. | [Three audited declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49213069006); written tiling and shape bridges. | [Recovering products of tiling systems from independent coordinates](../../PROOF-TOOLS.md#recovering-products-of-tiling-systems-from-independent-coordinates) |
| [m618](../m618/README.md) | Ch. 32 Problem 47. Affirmative in ZFC, even for n≥2: small disjoint obstacles cannot block opposite product faces; recover an avoiding continuum neighborhood and transport it through the finite-fibre symmetric quotient. Illanes–Martínez-Montejano (2011) credited. | [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49373334361); complete written proof. | [Recovering ordered interval crossings from disjoint clopen patches](../../PROOF-TOOLS.md#recovering-ordered-interval-crossings-from-disjoint-clopen-patches) |
| [m721](../m721/README.md) | Ch. 35 Problem 29. Kelley is equivalent to one-sided approximation of individual arcs with perturbed endpoints. | [See proof and verification scope](../m721/README.md) | [Recovering Kelley approximation one arc at a time](../../PROOF-TOOLS.md#recovering-kelley-approximation-one-arc-at-a-time) |
| [m771](../m771/README.md) | Ch. 36 Problem 5.9. A totally disconnected transverse image and a line-embeddable fiber exclude singleton disk interiors. | [See proof and verification scope](../m771/README.md) | [Ruling out a two-dimensional patch by a transverse coordinate](../../PROOF-TOOLS.md#ruling-out-a-two-dimensional-patch-by-a-transverse-coordinate) |
| [m826](../m826/README.md) | Exact characterization of all targets via a single canonical finite-convergence forest and a set-sized fixed-point deletion test. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49418605765); complete written proof. | [Building one finite-depth forest of convergence witnesses](../../PROOF-TOOLS.md#building-one-finite-depth-forest-of-convergence-witnesses) |
| [m834](../m834/README.md) | Effective descent in Unif iff surjectivity and uniform simultaneous two-edge lifting. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413638524); complete written proof. | [Coding incidence types and keeping a shared middle point](../../PROOF-TOOLS.md#coding-incidence-types-and-keeping-a-shared-middle-point) |
| [m1061](../m1061/README.md) | Ch. 46 Q8. Linear equivalence iff two-sided finite orbit-distance tests with coverage succeed at all scales. | [See proof and verification scope](../m1061/README.md) | [Recovering tiling equivalence from two-sided distance tests](../../PROOF-TOOLS.md#recovering-tiling-equivalence-from-two-sided-distance-tests) |
| [m1069](../m1069/README.md) | Ch. 46 Q16. A translation-graded quiver algebra recovers continuous eigenvalues by homogeneous commutation. | [See proof and verification scope](../m1069/README.md) | [Reading dynamical eigenvalues from translation commutation](../../PROOF-TOOLS.md#reading-dynamical-eigenvalues-from-translation-commutation) |
| [m1161](../m1161/README.md) | Ch. 52 Q11. No for infinite algebras. Continuum many independent elements with infinitely many prescribed antichain witnesses per pattern. | [Written + Lean lemma](../../research/Compact-trace-audit.md) | [Keeping all finite Boolean patterns independent](../../PROOF-TOOLS.md#keeping-all-finite-boolean-patterns-independent) |
| [m1349](../m1349/README.md) | Negative in ZFC: Bing–Michael's zero-dimensional normal metacompact space fails property C; explicit reconstruction by finite-support observers and compatible Delta-system patterns. Bing, Michael and TBE-OP-2915 credited. | [Three finite-pattern declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440815560); written global proof. | [Making each coordinate test see finitely many points](../../PROOF-TOOLS.md#making-each-coordinate-test-see-finitely-many-points) |
| [m1428](../m1428/README.md) | Two-point Boolean algebra and kernel-pair recovery; exact classification with weight distinction. Classical inputs credited. | [Seven auxiliary declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49450225742) | [Recovering a compact-space functor from two-point tests](../../PROOF-TOOLS.md#recovering-a-compact-space-functor-from-two-point-tests) |
| [m1429](../m1429/README.md) | Affirmative counterpart of Shchepin's spectral theorem for generalized normal functors, with standard continuous surjective spectra, completeness and weight bounds; one Hilbert-cube probe removes bicommutativity. Classical spectral antecedent credited. | [Seven auxiliary declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49455942066); written spectral proof. | [Testing kernel inclusion on the Hilbert cube and marking tuples](../../PROOF-TOOLS.md#testing-kernel-inclusion-on-the-hilbert-cube-and-marking-tuples) |
| [m1229](../m1229/README.md) | Affirmative by F_sigma closed-layer recovery, classical antecedent credited. | [Audited cover refinement](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49419965166); written application. | [Getting a point-finite refinement from increasing closed sets](../../PROOF-TOOLS.md#getting-a-point-finite-refinement-from-increasing-closed-sets) |
| [m1234](../m1234/README.md) | Dense hereditarily metacompact rational span; extends the credited ordinal construction. | [Three Lean finite-rank declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413984580); written topology. | [Ranking finite coefficient lists](../../PROOF-TOOLS.md#ranking-finite-coefficient-lists) |
| [m1476](../m1476/README.md) | Affirmative geometric answer in ZFC: a fixed Hausdorff-dimension-zero Cantor carrier plus one interval preserves the entire embeddability quotient; Borel-only representations are impossible in general. Classical clopen coding and published cardinal obstruction inputs credited. | [Three Lean kernels and independent focused replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49168756461); geometric proof written. | [Keeping embeddability under a change of carrier](../../PROOF-TOOLS.md#keeping-embeddability-under-a-change-of-carrier) |
| [m1497](../m1497/README.md) | Nontransitive anti-atoms exist in ZFC on every infinite set: unique short directed paths and subpolynomial rank partitions force every transitive refinement of a nondiscrete quasi-uniformity to be discrete. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49426059435); complete written proof. | [Separating bounded-length paths by rank or first difference](../../PROOF-TOOLS.md#separating-bounded-length-paths-by-rank-or-first-difference) |
| [m1498](../m1498/README.md) | Intrinsic criterion for infima of quasi-uniform anti-atoms by joint Stone edge closure and minimal point hulls; universal assertion refuted by m1499/m1500. | [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49422319650); complete written proof. | [Composing adjacent edges in a Stone space](../../PROOF-TOOLS.md#composing-adjacent-edges-in-a-stone-space) |
| [m1542](../m1542/README.md) | Affirmative in ZFC: rectangular cofinal accumulation recovers pseudocompactness of the mixed product, then the Stone–Čech dimension inequality applies. | [Three audited Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49195162662); credited reconstruction using published group and dimension theorems. | [Recovering pseudocompactness from common rectangular hits](../../PROOF-TOOLS.md#recovering-pseudocompactness-from-common-rectangular-hits) |
| [m1560](../m1560/README.md) | Negative in ZFC for compact spaces, metrizable compacta and manifolds: odd-sphere stereographic translation and comparison of two distances produce a separately continuous Mal'tsev operation on S^5, whereas Adams's H-space obstruction excludes every jointly continuous one. | [Five scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49614866615); complete written continuity and H-space obstruction. | [Selecting pointed transport by comparing two distances](../../PROOF-TOOLS.md#selecting-pointed-transport-by-comparing-two-distances) |
| [m1567](../m1567/README.md) | Affirmative in ZFC: finite/countable productivity and mixed Polish products. Credited transfer. | [Countable Polish product in Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49311578608); explicit written metric proof. | [Using a weighted product metric](../../PROOF-TOOLS.md#using-a-weighted-product-metric) |
| [m1570](../m1570/README.md) | Necessary-and-sufficient tests for realizability as greatest, minimal or least equivariant compactification: the canonical group Homeo(K;X) eliminates all acting-group choices, and scalar oscillation and single-pair invariant equivalence saturation give explicit tests. | [Five scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49617573363); complete written characterization. | [Recovering extremal compactifications from their canonical action](../../PROOF-TOOLS.md#recovering-extremal-compactifications-from-their-canonical-action) |
| [m1583](../m1583/README.md) | Exact compact-lift characterization by sequence neighborhoods, via a compact remainder argument and the universal sum of convergent sequences. | [Written reconstruction](../m1583/README.md); Lin–Li–Ge credited | [Pulling a sequence neighborhood back to a compact carrier](../../PROOF-TOOLS.md#pulling-a-sequence-neighborhood-back-to-a-compact-carrier) |
| [m1585](../m1585/README.md) | Negative in ZFC via compact exhaustion and diagonal selection; classical source theorem credited | [Three Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49150416544) | [Excluding sigma-compactness by a coordinate diagonal](../../PROOF-TOOLS.md#excluding-sigma-compactness-by-a-coordinate-diagonal) |
| [m1590](../m1590/README.md) | Affirmative in ZFC, strong Sigma-star product with the unit interval implies strong Sigma factor | [Five Lean declarations and two detector replays](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49155520816) | [Finding a vertical interval retained by a closed network member](../../PROOF-TOOLS.md#finding-a-vertical-interval-retained-by-a-closed-network-member) |
| [m1591](../m1591/README.md) | Negative in ZFC; open finite-to-one regular countable image without countable k-network | [Five Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49153458457) | [Removing thin selections while retaining open images](../../PROOF-TOOLS.md#removing-thin-selections-while-retaining-open-images) |
| [m1593](../m1593/README.md) | Affirmative in ZFC, regular k-space with sigma-CF quasi-base is metrizable | [Six Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49154089306/job/151207454199) | [Flattening two sequential closures by finite traces](../../PROOF-TOOLS.md#flattening-two-sequential-closures-by-finite-traces) |
| [m1594](../m1594/README.md) | Sufficient dynamical conditions in ZFC, including genuine saddles: reverse selected commuting flow directions on a common compact trapping neighborhood to recover an asymptotically stable attractor. | [Three scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49484100951); written common-block and shape argument. | [Recovering polyhedral shape by selective time reversal](../../PROOF-TOOLS.md#recovering-polyhedral-shape-by-selective-time-reversal) |
| [m1597](../m1597/README.md) — fixed point indices | Negative for general periodicity by the project's direct polar-map counterexample and winding-degree computation; full sequence classification credited to Hernández-Corbato–Ruiz del Portal (2015). Written argument. | [Proof and verification scope](../m1597/README.md) | [Recovering periodicity obstructions from winding numbers](../../PROOF-TOOLS.md#recovering-periodicity-obstructions-from-winding-numbers) |
| [m1606](../m1606/README.md) | Q13. Intrinsic characterization by signed norm matrices and two well-founded trees on dense traces. Written proof with Lean kernel. | [Proof and verification scope](../m1606/README.md) | [Testing a cover by two kinds of Cauchy sequences](../../PROOF-TOOLS.md#testing-a-cover-by-two-kinds-of-cauchy-sequences) |

### Case-specific proof steps

These proof links are kept separate where the reuse of a shared tool has not been established.

| Problem | Contribution | Verification | Proof step |
|---|---|---|---|
| [P24](../P24/README.md) | Negative in ZFC by splitting ordinal ladders. Every compact subset is metrizable Gδ, yet there is no base of countable order. | [noBCO](../P24/Ladder.lean#L133) and [compact_code](../P24/Ladder.lean#L168), Lean cores | [Splitting an ordinal ladder without splitting compact traces](../P24/README.md) |
| [P27 — small diagonal](../P27/README.md) | Affirmative by transfer to the order topology | [Transfer verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48480162033); metrization follows from published results | [Transferring the small-diagonal test to the order topology](../P27/README.md) |
| [P30](../P30/README.md) | Affirmative: project CCC vertical-fibre counting obstruction and gamma-to-Lindelöf transfer; Todorčević's published existence theorem and classical incompatibility credited. | [Existing audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48452236510) | [Counting vertical fibers to exclude Souslin suborders](../P30/README.md) |
| [P35 — pseudocompact groups](../P35/README.md) | Every Hausdorff pseudocompact group is 2-starcompact | [Main theorem verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485220106); application uses two published results | [Transferring pseudocompactness to the product before the star test](../P35/README.md) |
| [P70 — sufficient real-function conditions](../P70/README.md) | Compact generation gives a sufficient condition for all three real properties asked for. [Proof in Lean](../P70/P70Book.lean). | See linked proof and audit. | [Using compact generation for the sufficient real-function conditions](../P70/README.md) |
| [m167](../m167/README.md) | Ch. 7 Q20. Absolute resolvability by two-coloring finite word derivations, with both topology conventions. | Written | [Coloring finite word derivations](../m167/README.md) |
| [m188](../m188/README.md) | Ch. 8 Q9. Upper Fell hyperspace criterion in every finite power and a countable box obstruction. | [Written + Lean lemma](../../research/Compact-trace-audit.md) | [Translating cover tests into the upper Fell hyperspace](../m188/README.md) |
| [m229](../m229/README.md) | Ch. 9 Q4.2. Yes for the stated uncountable size under MA. A subgroup of size ℵ₁ with the Borel γ-property in all finite powers. | Written | [Meeting finite-power Borel cover requirements under MA](../m229/README.md) |
| [m296](../m296/README.md) | Q10.5. Yes consistently. Sparse integer support coding gives Menger without Rothberger in the Weiss model. | Written | [Coding sparse supports by integer sequences](../m296/README.md) |
| [m298](../m298/README.md) | Q10.7. Under CH a subgroup of ℤ^ω of size continuum satisfies S₁(BΩ,BΓ) in every finite power by simultaneous integer tests. | Written | [Scheduling simultaneous integer tests in every finite power](../m298/README.md) |
| [m300](../m300/README.md) | Ch. 9 Q11.2. Independent. Direct fresh-coordinate construction for p < p* and a Fubini ultrafilter proof of the CH side. Machura–Shelah–Tsaban credited. | Written | [Adding fresh coordinates to distinguish refinement relations](../m300/README.md) |
| [m349](../m349/README.md) | Affirmative in ZFC: Polish-domain stratifiability plus explicit clopen cylinder escape verifies the Mizokami–Shimane closed-cover criterion. Tamano (2008), Theorem 1 and Lemma 1, credited. Complete written reconstruction; four Lean kernels independently compiled, standard axioms only. | [Four declarations and independent detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49314349332); written topology. | [Escaping compact tests by a clopen cylinder](../m349/README.md) |
| [m375](../m370-m384/README.md#m375) | Ch. 17 Q7, least admissible topology. Negative in ZFC: matched-pair reversals and the intersection of one-nonisolated-point refinements exclude a coarsest topology preserving the selection. Hrušák–Martínez-Ruiz (2010), Proposition 3.3, credited. | [Shared Lean core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456); full written proof. | [Reversing matched pairs to test minimality of a topology](../m370-m384/README.md#m375) |
| [m376](../m370-m384/README.md#m376) | Ch. 17 Q8, topology determined by every weak selection. Affirmative in ZFC: separated interval components accumulating at zero give a noncompact, disconnected, non-locally-connected example. Finite ray exclusion; Hrušák–Martínez-Ruiz (2010), Example 3.8, credited. | [Shared Lean core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456); full written proof. | [Isolating interval components with weak selections](../m370-m384/README.md#m376) |
| [m384](../m370-m384/README.md#m384) | Ch. 17 Q17, compact-hyperspace selection. Affirmative in ZFC: countable clopen separation, a continuous real injection and compact-minimum threshold. Uses the chapter's clopen-separation definition of total disconnectedness. Michael (1951) and Gutev (2007) credited. | [Shared Lean core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456); full written proof. | [Selecting by a real-coordinate minimum on a compact set](../m370-m384/README.md#m384) |
| [m423](../m423/README.md) | Affirmative consistently: the project’s metric diagonal selection meets every row in the Hrušák–Ramos-García model. | [Lean selection lemma](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49177745875); forcing input cited | [Meeting each selection row by metric diagonals](../m423/README.md) |
| [m532](../m532/README.md) | Negative in ZFC: doubling an indecomposable continuum along a closed nowhere dense separator gives a decomposable metric continuum with multiple dense tendril classes. | [Four audited Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49191078071); written classical continuum inputs; Mouron–Ordoñez (2016) credited. | [Doubling a continuum along a closed separator](../m532/README.md) |
| [m606](../m606/README.md) | Ch. 32 Problem 35. Affirmative in ZFC: a planar neighborhood of X in C(X) yields a 2-cell neighborhood. Reconstruct the published López–Ordoñez argument using strict Whitney levels, sliding-window unions and the planar triod obstruction. | [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49378433891); complete written proof. | [Sliding across strict Whitney levels](../m606/README.md) |
| [m649](../m649/README.md) | Ch. 34 Question 3. Affirmative: the nondegenerate homogeneous nonseparating plane continuum is the pseudoarc. Deduction from Hoehn–Oversteegen and the m603–604 monotone-circle obstruction. | Written classical deduction; not Lean-formalized. | [Excluding a monotone circle quotient in the plane](../m649/README.md) |
| [m1141](../m1141/README.md) | Ch. 50 Q8.1. Negative. The Mykhaylyuk–Pol example lifts to two extremally disconnected factors. | Written | [Lifting a counterexample through extremally disconnected factors](../m1141/README.md) |
| [m624](../m624/README.md) | Ch. 32 Problem 53. Affirmative in ZFC: uncountably many pairwise nonhomeomorphic ray compactifications of any nondegenerate metric continuum, via diagonal ordered excursion budgets. Published answer of Martínez-de-la-Vega and Minc (2014) credited; no priority claim. | [Local Lean audit + replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49363491749); complete written argument. | [Separating ray compactifications by excursion data](../m624/README.md) |
| [m697](../m697/README.md) | Ch. 35 P9. Negative in ZFC: the square maps monotonically onto an arc and contains an arc. Sufficient added hypothesis: local connectedness and a surjection onto a dendrite with at most countably many nondegenerate circle-free fibres. Written circle separation proof. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940); full written topology. | [Testing the lifting claim with a monotone square projection](../m697/README.md) |
| [m700](../m700/README.md) | Negative in ZFC: finite P(f) is closed, so Li–Ye (1999) gives CR(f)=P(f); the written epsilon-chain argument gives Omega(f)⊂CR(f). Independent transfer. | [Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599); written dynamics and topology. | [Sending a return chain into the chain-recurrent set](../m700/README.md) |
| [m1059](../m1059/README.md) | Negative in ZFC: prescribed half-phase drift destroys proximality under a deformation of interval tiling hulls. | [Four audited declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49214816465); complete written construction, not end-to-end Lean. | [Changing proximality by a marked suspension deformation](../m1059/README.md) |
| [m1066](../m1066/README.md) | Ch. 46 Q13. Integer near-return criterion for topological weak mixing without FLC. | [See proof and verification scope](../m1066/README.md) | [Detecting weak mixing with integer near-returns](../m1066/README.md) |
| [m1155](../m1155/README.md) | Ch. 52 Q7. Grothendieck C(K) characterized by a forbidden pattern of finite lists, closed sets and open sets. | [Written + Lean lemma](../../research/Compact-trace-audit.md) | [Testing Grothendieckness through finite lists and closed sets](../m1155/README.md) |
| [m1163](../m1163/README.md) | Affirmative in ZFC: dense-sample evaluation and operator conjugacy transfer Schlackow’s separable Koszmider compactum to a closed subspace of ℓ∞. | Written transfer; published compactum credited | [Conjugating operators through dense evaluation](../m1163/README.md) |
| [m1168](../m1168/README.md) | Ch. 52 Q18. Yes in ZFC. Simultaneous scalar recovery and a common c₀ carrier on weak-operator separable families. | [Three Lean lemmas](../m1168/audit.txt), written theorem | [Recovering scalar values on a common c₀ carrier](../m1168/README.md) |
| [m913](../m913/README.md) | Negative in ZFC: an infinite discrete hereditarily non-topologizable group times the circle is nondiscrete, categorically compact and noncompact. Explicit quotient-fiber and product transfer; Klyachko–Olshanskii–Osin (2013) and Dikranjan–Uspenskij credited. | [Two algebraic Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49475679681); written topological transfer. | [Recovering closed subgroup projections from kernel quotients](../../PROOF-TOOLS.md#recovering-closed-subgroup-projections-from-kernel-quotients) |
| [m1407](../m1407/README.md) | Negative: project local-capture simplification replacing Claim 2's longer pigeonhole step; published Banakh–Bonnet–Kubiś result and club method credited. | [Existing audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49146560943) | [Propagating a local capture along an ordinal club](../m1407/README.md) |
| [m1451](../m1451/README.md) | Negative: independent finite clopen separator proof excludes a finite cusp exhaustion without invoking identification of the end space; classical cusp theorem credited. | [Existing audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166251531) | [Using finite clopen partitions to obstruct a cusp exhaustion](../m1451/README.md) |
| [m1461](../m1461/README.md) | Complete finite-trace characterization; not a co-SM sufficiency claim | [Three independent Lean kernels](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166854260/job/151248276431); written ultrafilter reconstruction. | [Recovering a function universal from finite uniform traces](../m1461/README.md) |
| [m1474](../m1474/README.md) | Structural ZFC answer: hereditary powerset realization in every continuum-sized subspace of a Polish space; Cantor-free cofinality exceeds the continuum; no coatom below the Cantor class. Prior global representation credited; no priority claim. | [Three Lean kernels and independent automatic replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49170414133); transfinite proofs written. | [Realizing embeddability subsets inside a Polish carrier](../m1474/README.md) |
| [m1523](../m1523/README.md) | Equivalent to the Suslin Hypothesis: project countable-frontier verification of the published ray compactification counterexample, with the published metrizability theorem for the affirmative direction. | [Four audited core lemmas](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49201285687); written proof with published existence and consistency inputs. | [Controlling the frontier of a ray compactification](../m1523/README.md) |
| [m1566](../m1566/README.md) | Negative in ZFC for lambda-spaces; cardinal-restricted universal assertion iff b = aleph_1. Explicit counterexample, credited characterization. | [Three relevant Lean kernels and detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49311578608); full written proof. | [Building an eventual-growth chain and excluding perfect subsets](../m1566/README.md) |
| [m1603](../m1603/README.md) | Q10. Both movable and nonmovable Hausdorff limits occur with the same homotopy types, by attaching lifted arcs. Written proof with Lean kernel. | [Proof and verification scope](../m1603/README.md) | [Attaching lifted arcs while preserving the chosen homotopy type](../m1603/README.md) |
| [m1605](../m1605/README.md) | Q12. Negative. A Boolean group can have a discontinuous character although every strict refinement makes all characters continuous. Written proof with Lean kernel. | [Proof and verification scope](../m1605/README.md) | [Comparing the characters made continuous by strict refinements](../m1605/README.md) |

[Derived results](../derived/README.md) are listed separately from complete solutions to problems in the book.

## Related conjectures resolved in the project

[Equality of extension constants, P1010 / Repovš–Zarichnyi Question 5.1](../derived/P1010Equality/README.md): negative, lambda=1 < Lambda=15/14, Lean verified. The original book question's general comparison remains unresolved. Independent review pending.

| [m1597](../m1597/README.md) | Negative for general periodicity by the project's direct polar-map counterexample and winding-degree computation; full sequence classification credited to Hernández-Corbato–Ruiz del Portal (2015). Written argument. | Written; no Lean claim. |
| [m1603](../m1603/README.md) | Q10. Both movable and nonmovable Hausdorff limits occur with the same homotopy types, by attaching lifted arcs. | Written proof · Lean kernel |
| [m1605](../m1605/README.md) | Q12. Negative. A Boolean group can have a discontinuous character although every strict refinement makes all characters continuous. | Written proof · Lean kernel |
| [m1606](../m1606/README.md) | Q13. Intrinsic characterization by signed norm matrices and two well-founded trees on dense traces. | Written proof · Lean kernel |

### Complete variants of questions (not counted as full numbered resolutions)

- [m143 — literal printed-extract variant](../m143/README.md#edition-and-notation-control): independent finite-carrier counterexample; canonical draft answer remains literature-only.

- [m1495 — finite nonisolated remainder](../m1495/README.md): original finite-defect characterization and finite-group consequence; [three audited Lean lemmas and independent detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173238870). Classical special cases credited. Not a full marginal closure.

- [m1472–m1473 — universal-order transfer and quotient obstruction](../../research/M1472-M1473-Transfer.md): project written proofs for the specified classes, not full classifications; no fresh Lean audit.
- [m1475 — hereditary representation at larger Hausdorff cardinals](../../research/M1475/README.md): closed-graph extension for Hausdorff spaces with an infinite network of cardinal lambda and size 2^lambda; [audited graph-core bridge](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173244200). Not the full arbitrary-space question.


- [m1477 — exact unrestricted and countable cases](../m1477/README.md): Exact unrestricted minimum five; exact countably infinite bottleneck number three. For arbitrary infinite cardinality, general and conditional lower bounds are proved; the exact uncountable-cardinal values remain undetermined. [Four audited Lean kernels and automatic independent replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49169731353). Original project proof; not external-only and not counted twice or as a complete arbitrary-cardinal classification.

[P1008 vector-space variant](../derived/P1008Vector/README.md): negative proof verified in Lean. Original left-invariant group question remains unresolved here.
