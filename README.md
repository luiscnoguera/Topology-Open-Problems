# Topology Open Problems: A Research Program

We solve problems from *Open Problems in Topology II* and reuse proof tools across the book. [Credits for the methods we use](CREDITS.md).

Entries in each section follow their order of appearance in the book; unnumbered questions are placed by chapter.

**Volume II progress · 1,613 numbered items in the complete prepublication**

![Progress: 190 project resolutions, 70 external-only decisions, and 1,353 with no closure recorded here, out of 1,613 numbered items](assets/progress.svg)

<sub>[Pending questions](research/pending-inventory/README.md) · Project proofs with published antecedents appear under Our solutions; each marginal counts once. [Both-proof index](research/DUAL-SOLUTIONS.md). The blue segment includes questions not yet checked in the literature. [Counting method, edition limits, and statement crosswalk](research/PROGRESS-DENOMINATOR.md).</sub>

## Our solutions

Project-developed proofs, distinct alternative arguments and verified reconstructions belong here even when the conclusion was published previously. Published antecedents and shared methods are credited in the manuscripts and the [proof provenance index](research/DUAL-SOLUTIONS.md). Count each marginal once. Literature-only answers are listed separately.

| Problem | Result |
|---|---|
| [P4](solved/P4/README.md) | Order characterization of separable metric cleavability by paired converging sequences. |
| [P5](solved/P5/README.md) | Order characterization of divisibility by open sets by one-sided convergence. |
| [P6](solved/P6/README.md) | Real cleavability iff separable metric cleavability and countably many nondegenerate components (at most). |
| [P10](solved/P10/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). |
| [P11](solved/P11/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). |
| [P12](solved/P12/README.md) | Conditional in ZFC: complete a Souslin line to a compact LOTS, then transfer hereditary Lindelöfness and first countability to apply Gruenhage’s theorem on every subspace. |
| [P14](solved/P14/README.md) | Affirmative in ZFC: recover hereditary Lindelöfness and first countability of every subspace, then apply Gruenhage’s theorem. |
| [P18](solved/P18/README.md) — off-diagonal separability | A compact lexicographic counterexample |
| [P19](solved/P19/README.md) — Souslin spaces | Negative, using countable cuts off the diagonal |
| [P20](solved/P20/README.md) — off-diagonal rectangular cover | Affirmative in ZFC, combining published results |
| [P22](solved/P22/README.md) | Equivalent to the existence of a Souslin tree. Project reconstruction of the published argument credited to Gruenhage. |
| [P23](solved/P23/README.md) — irrational Sorgenfrey line | Affirmative in ZFC; ranked split-interval Scott domain. Endpoint-retention core verified in Lean; complete topological construction written. |
| [P24](solved/P24/README.md) | Negative in ZFC by splitting ordinal ladders. Every compact subset is metrizable Gδ, yet there is no base of countable order. |
| [P26](solved/P26/README.md) — heredity of weak perfection in GO-spaces | Affirmative in ZFC, even for GO-subspaces of weakly perfect T₁ spaces |
| [P27 — small diagonal](solved/P27/README.md) | Affirmative by transfer to the order topology |
| [P28](solved/P28/README.md) — branch orders excluding a copy in each node | ZFC classification by countably many monotone quotients with closed joint image. [Lean reconstruction](solved/P28/Quotients.lean#L475) |
| [P29](solved/P29/README.md) — representation by countable trees | ZFC characterization: removing a countable subset leaves a Gδ subset of ℝ |
| [P30](solved/P30/README.md) — Aronszajn lines without Souslin suborders | Affirmative: project CCC vertical-fibre counting obstruction and gamma-to-Lindelöf transfer; Todorčević's published existence theorem and classical incompatibility credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48452236510). |
| [P31 — Aronszajn trees](solved/P31/README.md) | A Souslin subtree obtained by pruning to cones with interior |
| [P35 — pseudocompact groups](solved/P35/README.md) | Every Hausdorff pseudocompact group is 2-starcompact |
| [P49 — restricted Niemytzki planes](solved/P49/README.md) | ZFC characterization: property (a) iff the boundary subset of the real line is a Δ-set. Both directions proved; tangent-score bridge verified in Lean. |
| [P53](solved/P53/README.md) — greatest splitting topology | Direct finite-rectangle open-set criterion and exact saturation closure; certified derived characterization, based on P57 and classical continuous convergence. [`open_test`](solved/P53/P53RectangularClosure.lean#L19), [`closure_formula`](solved/P53/P53RectangularClosure.lean#L45). |
| [P54](solved/P54-P55/README.md) — regularity of the greatest splitting topology | Negative in ZFC. The project's Lean-certified sequentialization bridge applies Schröder's 2009 counterexample to the book question. [Lean bridge: `natural_closed_iff_compact_sequences`](solved/P54-P55/P54SequentialTransfer.lean#L172). |
| [P55](solved/P54-P55/README.md) — Tychonoffness of the greatest splitting topology | Negative in ZFC by the same transfer: the target is discrete and Tychonoff, but Schröder's function space is not regular. [Lean bridge: `natural_closed_iff_compact_sequences`](solved/P54-P55/P54SequentialTransfer.lean#L172). |
| [P56](solved/P56/README.md) — given-class test spaces | Exact characterization by mutual saturation and cofinal bad profiles, for both splitting and admissibility. Arbitrary fixed Y,Z; Lean book-level equivalence. [`P56_book`](solved/P56/P56P57Certificates.lean#L649). |
| [P57](solved/P57/README.md) — universal test spaces | Exact characterization by rectangular FIP saturation and centered-filter witnesses. Both predicates, arbitrary fixed Y,Z; Lean book-level equivalence. [`P57_book`](solved/P56/P56P57Certificates.lean#L657). |
| [P58 — classes closed under greatest splitting](solved/P58-P59/README.md) | Exact description by class intervals with a hitting condition. [Proof in Lean](solved/P58-P59/ClassRecovery.lean). |
| [P59 — class membership and admissibility](solved/P58-P59/README.md) | Exact description by class intervals with an evaluation condition. [Proof in Lean](solved/P58-P59/ClassRecovery.lean). |
| [m59](solved/m59/README.md) | Ch. 3 Problem 7. Negative in ZFC: the two-valued Isbell space on the Arens contour is not regular, by the finite-deletion and full-row closure obstruction. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49209792940). |
| [m60](solved/m60/README.md) | Ch. 3 Problem 7. Negative in ZFC: the same Isbell space with a discrete two-point target is not Tychonoff. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49209792940). |
| [P62–P63 — consonance detectors](solved/P62-P63/README.md) | A characterization for domains with no separation assumptions |
| [P65–P67](solved/P65-P67/README.md) | Negative via a common target ℕ ⊔ S and a target-retract proof using a published base counterexample. |
| [P68 — universal concordance detector](solved/P68/README.md) | Negative in ZFC: any fixed family of targets admits one simultaneous harmonic domain that fails self-concordance. [`familyCounterexample`](solved/P68/Detector.lean#L358). |
| [P70 — sufficient real-function conditions](solved/P70/README.md) | Compact generation gives a sufficient condition for all three real properties asked for. [Proof in Lean](solved/P70/P70Book.lean). |
| [P71](solved/P71/README.md) | Alternative affirmative answer via the project’s sequential fan. |
| [P72](solved/P72-P73/README.md#failure-of-the-two-requested-properties) — point-countable type | Affirmative in ZFC: the sequential fan is real-harmonic but not of point-countable type. |
| [P73](solved/P72-P73/README.md#failure-of-the-two-requested-properties) — q-spaces | Affirmative in ZFC: the same real-harmonic fan is not a q-space. |
| [P74 — harmonicity and consonance](solved/P74/README.md) | Z-harmonicity implies consonance for every domain exactly when Z contains a Sierpiński subspace. One domain witnesses every failure. [`classification`](solved/P74/Classification.lean#L12). |
| [P76 — consonance](solved/P76/README.md) | For a domain with a clopen basis, every nonindiscrete target detects consonance. A separate sufficient criterion uses sequential convergence of clopen masks. [`sequential_consonant`](solved/P76/MaskConvergence.lean#L355) |
| [P77 — concordance](solved/P77-P78/README.md) | For a Z-concordant domain, concordance is equivalent to corecompactness. [`P77_assuming`](solved/P77-P78/Domain.lean#L520). |
| [P78 — harmonicity](solved/P77-P78/README.md) | For a Z-harmonic domain, harmonicity is equivalent to having a basis of compact neighborhoods at every point. [`P78_assuming`](solved/P77-P78/Domain.lean#L524). |
| [P79 — real harmonicity](solved/P79/README.md) | Full-scope characterization by a common source map satisfying both certificates. [Proof in Lean](solved/P79/P79CommonPresentation.lean). |
| [P80 — real consonance](solved/P80/README.md) | Full-scope characterization by return-patch maps. [Proof in Lean](solved/P80/P80ReturnPatches.lean). |
| [P81 — real concordance](solved/P81/README.md) | Exact characterization for arbitrary spaces by maps from regular locally compact sources, using finite colors and cover-tree certificates. [`P81_cover_book`](solved/P81/P81CoverBook.lean#L162). |
| [P82](solved/P82-P83/P82-ESSENTIAL.md) — compact-covering s-images | Affirmative in ZFC via essential finite neighborhood covers. |
| [P83](solved/P82-P83/P83-COLUMNS.md) — point-countable cs*-networks | Negative in ZFC: a Fréchet column space without the uncountable fan. |
| [Ch. 49, Q5.3 — incomplete prototype information](solved/Ch49-Q5.3/README.md) | Complete reformulation of (iii): exact observable fidelity, persistence of possible types and of one reconstruction rule; sharp fixed-data characterization for compact prototypes, constructive regimes and impossibility results. Not universal reconstruction. |
| [Ch. 49, Q5.5 — algorithm stability](solved/Ch49-Q5.5/README.md) | Joint data/tolerance stability, exact failure radius, branch-complete margin certificates and effective tests for finite semialgebraic traces; adaptive interval-mesh reconstruction with sharp radius 1/40 and persistent stability. |
| [P1003](solved/P1003/README.md) | Alternative product proof via P1004’s ordinal obstruction calculus. |
| [P1004](solved/P1004/README.md) — products and transfinite dimension | An explicit uniform ordinal bound |
| [P1006](solved/P1006/README.md) — proper Nagata metric | Affirmative: explicit separated proper-net adaptation and audited proper target; Higes–Mitra's laminar metric method credited; numbering caveat retained. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663). |
| [P1007](solved/P1007/README.md) | Alternative coarse characterization of asymptotic dimension by an integer-valued metric. No preservation of the original topology is claimed. |
| [P1011](solved/P1011/README.md) — compact inverse semigroups | (a) no; [(b)](solved/P1011/P1011b.md) yes, without assuming Lawson or metrizability of the maximal groups; [(c)](solved/P1011/P1011c-hereditary.md) no, even in the hereditary variant; [(d)](solved/P1011/P1011d.md) no for all six classes |
| [P1012](solved/P1012/README.md) — WAC does not imply AC | A countably compact ordinal counterexample |
| [m116](solved/m116/README.md) — Ch. 5 Q8, C*- versus C-embedding of infinite products | Affirmative in ZFC: delayed two-channel tail oscillation yields continuous domination. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49163402558). |
| [m117](solved/m117/README.md) — Ch. 5 Q9, countable-product C-embedding | Affirmative: dominated finite-coordinate approximations and uniform correction. [Audited Lean kernel](solved/m117/WeightedCylinder.lean) · [axioms](solved/m117/axioms.txt). |
| [m118](solved/m118/README.md) — Ch. 5 Q10, P^γ-embedding of products | Affirmative in ZFC for every infinite γ, by m116 and the book's proved transfer. |
| [m129](solved/m129/README.md) — Ch. 6 Q1, double-arrow square | Affirmative in ZFC: exact rank 4, and finite powers have exact rank 2^r; [audited generic-fibre proof](solved/m129/GenericFibres.lean). |
| [m130](solved/m130/README.md) — Ch. 6 Q2, ordered square rank | Negative in ZFC: a compact LOTS of exact rank 3 has square in LΣ(≤7), not LΣ(9). [Lean kernel](solved/m130/GraphCarriers.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49159659705). |
| [m141](solved/m141/README.md) — Ch. 6 Q13, finite-valued USC images | Negative in ZFC via the three-point quotient of Avilés–Krupski's compactum. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49161159904). |
| [m142](solved/m142/README.md) — Ch. 6 Q14, compact metrizable-valued USC images | Negative in ZFC by the same counterexample; shared written proof and audited kernels. |
| [m144](solved/m144/README.md) — Ch. 6 Q16, absoluteness of compact LΣ(<ω) | Affirmative in ZFC (upward Wallman interpretation), by well-founded finite-core witness trees. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49162823217). |
| [m167](solved/m167/README.md) | Ch. 7 Q20. Absolute resolvability by two-coloring finite word derivations, with both topology conventions. |
| [m172](solved/m172/README.md) — Ch. 7 Q23, countable case | Negative in ZFC; Lipin's crossing-fibre rank construction, reconstructed and [four Lean kernels audited](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49236974748). |
| [m188](solved/m188/README.md) | Ch. 8 Q9. Upper Fell hyperspace criterion in every finite power and a countable box obstruction. |
| [m213](solved/m213-m214-m273/README.md#m213-both-consistency-directions) | Ch. 9 Q2.1(1). Relative independence: Scheepers versus finite gamma-to-omega selection; Peng's CH counterexample and Miller-model finite-power transfer, credited Peng and Zdomskyy. [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216). |
| [m214](solved/m213-m214-m273/README.md#m214-finite-capture-without-forcing-or-product-assumptions) | Ch. 9 Q2.1(2). Affirmative in ZFC: Hurewicz implies finite gamma-to-omega selection; indexed nested-interval reconstruction, credited Peng and Tsaban. [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216). |
| [m229](solved/m229/README.md) | Ch. 9 Q4.2. Yes for the stated uncountable size under MA. A subgroup of size ℵ₁ with the Borel γ-property in all finite powers. |
| [m234](solved/m234/README.md) | Ch. 9 Q6.2 Sfin(Γ,Ω), Fσ heredity. Affirmative in ZFC; direct diagonal padding, with Orenshtein–Tsaban (2011), Corollary 2.4 credited. |
| [m235](solved/m235/README.md) | Ch. 9 Q6.2 S1(Γ,Ω), Fσ heredity. Affirmative in ZFC; direct diagonal padding, with Orenshtein–Tsaban (2011), Corollary 2.4 credited. |
| [m239](solved/m239/README.md) | Ch. 9 Q6.5. Negative under CH. One chain modulo finite edits gives two γ-sets with non-Menger product. |
| [m240](solved/m240/README.md) | Ch. 9 Q6.6. Negative under CH, even for the square of one Gerlits–Nagy space built from m239. |
| [m244](solved/m244/README.md) | Ch. 9 Q6.10. Countable additivity of Sfin(Ω,Ω) in the Miller model and a two-summand obstruction under CH. |
| [m273](solved/m213-m214-m273/README.md#m273-reuse-the-project-counterexample-not-a-new-recursion) | Ch. 9 Q7.9. Relative independence: tagged gamma-set union separates omega from grouped omega selection under CH; equality under Borel's conjecture. Credits Miller–Tsaban–Zdomskyy and Laver. [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216). |
| [m281](solved/m281-m284/README.md#m281) | Ch. 9 Q8.6. Negative in ZFC: a free-ultrafilter coordinate cover blocks hereditary omega-to-large splitting. Project reconstruction with credit to Tsaban (2004). |
| [m282](solved/m281-m284/README.md#m282) | Ch. 9 Q8.6. Negative in ZFC: the same coordinate cover blocks hereditary omega-to-omega splitting. Project reconstruction with credit to Tsaban (2004). |
| [m283](solved/m281-m284/README.md#m283) | Ch. 9 Q8.6. Relative independence: a counterexample under CH; consistency of hereditariness by Tsaban’s model. Project reconstruction with credit to Tsaban (2004). |
| [m284](solved/m281-m284/README.md#m284) | Ch. 9 Q8.6. Negative in ZFC: a tower coordinate cover has no gamma subcover. Project reconstruction with credit to Tsaban (2004). |
| [m295](solved/m295/README.md) | Ch. 9 Q10.4. Yes under CH. Prefix coding retains a closed non-Menger rectangle in an unbounded strong measure zero group. |
| [m296](solved/m296/README.md) | Ch. 9 Q10.5. Yes consistently. Sparse integer support coding gives Menger without Rothberger in the Weiss model. |
| [m298](solved/m298/README.md) | Ch. 9 Q10.7. Under CH a subgroup of ℤ^ω of size continuum satisfies S₁(BΩ,BΓ) in every finite power by simultaneous integer tests. |
| [m300](solved/m300/README.md) | Ch. 9 Q11.2. Independent. Direct fresh-coordinate construction for p < p* and a Fubini ultrafilter proof of the CH side. Machura–Shelah–Tsaban credited. |
| [m308](solved/m308-m311/README.md#m308) | Ch. 9 Q12.5(1). Meager-additive products: grouped-cover allocation, credited Weiss (2009) and Zindulka (2019/2022). [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172). |
| [m309](solved/m308-m311/README.md#m309) | Ch. 9 Q12.5(2). Null-additive products: square-scheduled bounded rows and summable cubes, credited Weiss (2014) and Shelah (1995). [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172). |
| [m310](solved/m308-m311/README.md#m310) | Ch. 9 Q12.6(1). Meager-additivity under binary pullback: three-cylinder transfer, credited Weiss (2009) and Zindulka (2019/2022). [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172). |
| [m311](solved/m308-m311/README.md#m311) | Ch. 9 Q12.6(2). Null-additivity under binary pullback: three-cylinder transfer and bounded rows from published Shelah–Weiss inputs; Zindulka (2026 preprint) prior answer credited. [Lean core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172). |
| [m349](solved/m349/README.md) — Ch. 15 P5 | Affirmative in ZFC: compact-open real function space on the irrationals is M1. Explicit cylinder escape and closed oscillation cover, Tamano (2008) credited. [Lean audit and detector replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49314349332). |
| [m370](solved/m370-m384/README.md#m370) — Ch. 17 Q2, weak orderability | Negative in ZFC: an almost-disjoint tournament space with a continuous weak selection but no coarser linear-order topology. Alternating order comparisons; Hrušák–Martínez-Ruiz (2009), Theorem 2.7, credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). |
| [m371](solved/m370-m384/README.md#m371) — Ch. 17 Q3, locally compact weak orderability | Negative in ZFC: the same tournament Ψ-space is locally compact; the alternating comparisons obstruct every coarser linear-order topology. Hrušák–Martínez-Ruiz (2009) credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). |
| [m375](solved/m370-m384/README.md#m375) — Ch. 17 Q7, least admissible topology | Negative in ZFC: matched-pair reversals and the intersection of one-nonisolated-point refinements exclude a coarsest topology preserving the selection. Hrušák–Martínez-Ruiz (2010), Proposition 3.3, credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). |
| [m376](solved/m370-m384/README.md#m376) — Ch. 17 Q8, topology determined by every weak selection | Affirmative in ZFC: separated interval components accumulating at zero give a noncompact, disconnected, non-locally-connected example. Finite ray exclusion; Hrušák–Martínez-Ruiz (2010), Example 3.8, credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). |
| [m384](solved/m370-m384/README.md#m384) — Ch. 17 Q17, compact-hyperspace selection | Affirmative in ZFC: countable clopen separation, a continuous real injection and compact-minimum threshold. Uses the chapter's clopen-separation definition of total disconnectedness. Michael (1951) and Gutev (2007) credited. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456). |
| [m420](solved/C23-MALYKHIN/README.md) — Ch. 23 Problem 1 (Malykhin) | Independent relative to ZFC: the project's m421 Boolean finite-block construction under CH gives a countable (hence separable) nonmetrizable Fréchet group; Hrušák–Ramos-García (2014) supply the affirmative consistency model. [Shared audited kernel](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49177745875). |
| [m421](solved/m421/README.md) | Ch. 23 Q1. Independent. Boolean finite-block construction under CH with simultaneous selection. Hrušák–Ramos-García supply the negative model. |
| [m423](solved/m423/README.md) | Affirmative consistently: the project’s metric diagonal selection meets every row in the Hrušák–Ramos-García model. |
| [m532](solved/m532/README.md) — Ch. 30, Problem 25 | Negative in ZFC: doubling an indecomposable continuum along a closed nowhere dense separator gives a decomposable metric continuum with multiple dense tendril classes. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49191078071); classical continuum inputs credited. |
| [m633](solved/m633/README.md) | Ch. 33 Problem 9. Necessary-and-sufficient Kelley criterion for ordinary compact metric inverse limits using stable stage images, uniform projected marked-continuum tests and cofinal diagonal recovery. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49349958564). |
| [m634](solved/m634/README.md) | Ch. 33 Problem 10. Affirmative in ZFC for all permutation maps: stabilized finite Markov vertex counts yield component lifts and cofinal Kelley witnesses. Beane (2008) credited for the published answer; independent written proof. [Direct local Lean check](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49353938976/job/151882472474). |
| [m635](solved/m635/README.md) | Ch. 33 Problem 11. Negative in ZFC: no stationary upper-semicontinuous interval inverse limit is a 2-cell. Fixed-prefix tail-slice reconstruction of Nall's published result, without a surjectivity assumption. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49349958564). |
| [m1141](solved/m1141/README.md) | Ch. 50 Q8.1. Negative. The Mykhaylyuk–Pol example lifts to two extremally disconnected factors. |
| [m1142](solved/m1142/README.md) | Ch. 50 Q8.2. Namioka spaces characterized by finite incidence tests on open cuts and dense small oscillation. |
| [m1143](solved/m1143/README.md) | Ch. 50 Q8.3. Co-Namioka compacta characterized by adjacent cells of Boolean partitions. |
| [m1042](solved/m1042/README.md) — Ch. 44 Q42(a) | Negative in ZFC: explicit commuting left-right actions of BS(2,3) give a four-word-test neighborhood with no relatively compact approximation. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210096630). |
| [m1056](solved/m1056/README.md) | Ch. 46 Q3. Affirmative in ZFC: finite Cartesian products of canonical Sturmian cut-and-project tilings give quasiperiodic hulls of explicit polyhedral shape (S¹∨S¹)^d, metrically equivalent to toral Kronecker actions. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49213069006). |
| [m1057](solved/m1057/README.md) | Ch. 46 Q4. Negative in ZFC: a large multiple of a Penrose Kronecker factor plus a circle map representing a non-eigenfunction cohomology class gives a torus bundle not homotopic to any Kronecker factor. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49211890992). |
| [m1058](solved/m1058/README.md) | Ch. 46 Q5. Negative in ZFC: the same Penrose torus bundle has totally disconnected fibers and the original tiling flow has pure point discrete spectrum. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49211890992). |
| [m614](solved/m614/README.md) | Ch. 32 Problem 43. Negative in ZFC by the separated K5 × K5 chart and Skopenkov's nonembedding theorem; project reconstruction with published ingredients credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569). |
| [m621](solved/m621/README.md) — Ch. 32 Problem 50 | Negative in ZFC: S^1 is not contractible yet its marked-pair copy is a strong deformation retract of F_2(S^1), via the explicit symmetric sum/product segment interpolation. Morton (1967) credited; no priority claim. Complete written proof; audited interpolation/stopping kernels and independent detector replay. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49320234107). |
| [m622](solved/m622/README.md) | Ch. 32 Problem 51. Negative in ZFC by marked-point inverse Lipschitz recovery and graph isometry; published answer of Pellicer-Covarrubias credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569). |
| [m623](solved/m623/README.md) | Ch. 32 Problem 52. Negative in ZFC by the same marked-point recovery for every finite connected graph; published answer of Pellicer-Covarrubias credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569). |
| [m691](solved/m691/README.md) | Ch. 35 P4 (chaotic and strongly chaotic). Structural necessary-and-sufficient countable marked betweenness criteria via finite-cut cells, gap-free order embeddings and small-arc recovery. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49340455330). |
| [m692](solved/m692/README.md) | Ch. 35 P4 (rigid and strongly rigid). Structural necessary-and-sufficient countable branch-betweenness criteria via automorphisms and gap-free order injections, using the same small-arc recovery. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49340455330). |
| [m693](solved/m693/README.md) | Ch. 35 P5. Exact maximal light-map class for the five lifting equivalences: confluence over arcs (equivalently over locally connected subcontinua in compact metric spaces). Direct shrinking-component proof; Charatonik–Krupski credited. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940). |
| [m694](solved/m694/README.md) | Ch. 35 P6. Pointed dendrite lifts characterize the same maximal class; necessity uses arcs, sufficiency reduces to a light open restriction. Full written reconstruction. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940). |
| [m697](solved/m697/README.md) | Ch. 35 P9. Negative in ZFC: the square maps monotonically onto an arc and contains an arc. Sufficient added hypothesis: local connectedness and a surjection onto a dendrite with at most countably many nondegenerate circle-free fibres. Written circle separation proof. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940). |
| [m699](solved/m699/README.md) | Structural characterization in ZFC for the printed Omega(f)=P(f) definition: no nondegenerate dendrite, singleton only if permitted. The classical Collas–Klein interval odometer transfers along an arc retraction. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599). |
| [m700](solved/m700/README.md) | Negative in ZFC: finite P(f) is closed, so Li–Ye (1999) gives CR(f)=P(f); the written epsilon-chain argument gives Omega(f)⊂CR(f). Independent transfer. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599). |
| [m701](solved/m701/README.md) | Negative in ZFC: the classical Collas–Klein affine Cantor odometer on an arc has countable P(f) and continuum-sized Omega(f). Explicit digit and gap proof. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599). |
| [m704](solved/m704/README.md) | Ch. 35 P16. A dendrite is monotonically isolated iff its branch set is finite. Direct finite branch-skeleton reconstruction; infinite direction is Theorem 8.1 of Martínez-de-la-Vega–Mouron (2016), credited. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49332110056). |
| [m705](solved/m705/README.md) | Ch. 35 Conjecture 3.7. Affirmative in ZFC: finite branch points characterize monotone isolation. Same proof as m704, distinct printed marginal, not an independent theorem. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49332110056). |
| [m709](solved/m709/README.md) | Ch. 35 Problem 20. Contractions characterized by finite distance graphs with two prescribed boundary layers. |
| [m716](solved/m716/README.md) | Ch. 35 Problem 26. Hereditary contractibility characterized by stacks over Cauchy sequences of connected samples. |
| [m721](solved/m721/README.md) | Ch. 35 Problem 29. Kelley is equivalent to one-sided approximation of individual arcs with perturbed endpoints. |
| [m722](solved/m722/README.md) | Ch. 35 Problem 30. Deformation retractions characterized by finite subset stacks with fixed singleton columns. |
| [m723](solved/m723/README.md) | Ch. 35 Problem 31. Hyperspace retractions characterized by finite subset colorings with prescribed singleton values. |
| [m725](solved/m725/README.md) | Ch. 35 Problem 33. Metric continua admitting a mean characterized by full cliques on unordered pairs. |
| [m726](solved/m726/README.md) | Ch. 35 Problem 33. Dendroid case of the unordered-pair clique criterion, with unrestricted output vertices. |
| [m732](solved/m732/README.md) | Ch. 35 Problem 38. The same clique criterion for smooth dendroids, without internality or associativity. |
| [m735](solved/m735/README.md) | Ch. 35 Problem 40. Selectible dendroids characterized by controlled vertex choices on proximity-connected subsets. |
| [m736](solved/m736/README.md) | Ch. 35 Problem 40. Fan case of the internal finite selection criterion. |
| [m747](solved/m747/README.md) | Ch. 35 Problem 49. Affirmative in ZFC: a labelled interval quotient with a non-Borel endpoint set. Nikiel–Tymchatyn (1991) credited; saturated-cut reconstruction. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49324494279). |
| [m750](solved/m750/README.md) | Ch. 35 Problem 51. Negative in ZFC: two disjoint closed shore sets with nonshore union by alternating folds. Bobok–Marciňa–Pyrih–Vejnar (2014) credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49324494279). |
| [m751](solved/m751/README.md) | Ch. 36 Problem 3.6. Three orbits for a ray compactification iff the remainder is nondegenerate and passes marked matching. |
| [m753](solved/m753/README.md) | Ch. 36 Problem 3.8. Unique-cut two-orbit continua characterized by a cut, a noncut and a simultaneous matching test. |
| [m754](solved/m754/README.md) | Ch. 36 Problem 3.9. Pointed 2-homogeneity characterized by two simultaneous marks on finite nets. |
| [m756](solved/m756/README.md) | Ch. 36 P3.13. Affirmative in ZFC: an indecomposable circle-like continuum has exactly two orbits. Credited Pyrih–Vejnar cyclic pseudo-arc-block reconstruction with atomic fibre recovery and compatible rotations. [Local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49336672419). |
| [m758](solved/m758/README.md) | Ch. 36 Problem 3.18. Cut-free two-orbit finite graphs classified by vertex and unoriented edge transitivity after reduction. |
| [m763](solved/m763/README.md) | Ch. 36 Problem 4.17. Twice-coned nonsimply connected manifold homology spheres have two-orbit cones. |
| [m764](solved/m764/README.md) | Ch. 36 Problem 4.18. Suspensions of closed connected manifolds with intermediate mod-two homology have exactly two orbits. |
| [m771](solved/m771/README.md) | Ch. 36 Problem 5.9. A totally disconnected transverse image and a line-embeddable fiber exclude singleton disk interiors. |
| [m773](solved/m773/README.md) | Ch. 36 Problem 5.11. Two orbits on full, component-bounded and finite hyperspaces characterized by finite matching tests. |
| [m774](solved/m774/README.md) | Ch. 36 Problem 5.11. Exactly m orbits for each m > 1 characterized by lower and upper matching tests on hyperspace codes. |
| [m802](solved/m802/README.md) — Ch. 37 Question 27 | Affirmative in ZFC: a continuous minimum Whitney increment and joint inclusion-increasing expansion yield a strong deformation retract onto the ample subcontinua of every homogeneous metric continuum. Effros and Prajs–Whittington credited; complete written proof; audited moving minimum/stopping kernels and independent detector replay. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49320234107). |
| [m1059](solved/m1059/README.md) | Ch. 46 Q6. Negative in ZFC: a marked-block deformation destroys proximality via half-phase drift, even after independent shifts of representatives. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49214816465); complete written counterexample. |
| [m1061](solved/m1061/README.md) | Ch. 46 Q8. Linear equivalence iff two-sided finite orbit-distance tests with coverage succeed at all scales. |
| [m1066](solved/m1066/README.md) | Ch. 46 Q13. Integer near-return criterion for topological weak mixing without FLC. |
| [m1069](solved/m1069/README.md) | Ch. 46 Q16. A translation-graded quiver algebra recovers continuous eigenvalues by homogeneous commutation. |
| [m1060](solved/m1060/README.md) | Ch. 46 Q7. Affirmative in ZFC for changes of the two prototile lengths: all Sturmian tiling flows of the same irrational slope are linearly equivalent, by continuous real-intercept recovery and an explicit suspension conjugacy. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210839124). |
| [m1063](solved/m1063/README.md) | Ch. 46 Q10. Negative in ZFC: every Sturmian tiling flow has a nonconstant continuous circle eigenfunction, via conjugacy to a constant-roof suspension. [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210839124). |
| [m1155](solved/m1155/README.md) | Ch. 52 Q7. Grothendieck C(K) characterized by a forbidden pattern of finite lists, closed sets and open sets. |
| [m1159](solved/m1159/README.md) | Ch. 52 Q10(b). Independent relative to ZFC: ncs < gr in the random model, equality under CH. Direct general compact random-sign bound cov(N) ≤ gr. |
| [m1160](solved/m1160/README.md) | Ch. 52 Q10(c). Independent relative to ZFC: p < gr in the random model, equality under CH. Shared direct general compact random-sign proof. |
| [m1161](solved/m1161/README.md) | Ch. 52 Q11. No for infinite algebras. Continuum many independent elements with infinitely many prescribed antichain witnesses per pattern. |
| [m1163](solved/m1163/README.md) | Affirmative in ZFC: dense-sample evaluation and operator conjugacy transfer Schlackow’s separable Koszmider compactum to a closed subspace of ℓ∞. |
| [m1168](solved/m1168/README.md) | Ch. 52 Q18. Yes in ZFC. Simultaneous scalar recovery and a common c₀ carrier on weak-operator separable families. |
| [m1411](solved/m1411/README.md) — Ch. 60 Q3.6, countable-tightness groups | Negative in ZFC for both AM and AD, by embedding the van Douwen space in a countable abelian topological group; [audited transfer](solved/m1411/GroupTransfer.lean). |
| [m1407](solved/m1407/README.md) — scattered compact means | Negative: project local-capture simplification replacing Claim 2's longer pigeonhole step; published Banakh–Bonnet–Kubiś result and club method credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49146560943). |
| [m1414](solved/m1414/README.md) — Ch. 60 Q3.9, countable regular AM-spaces | Negative in ZFC via van Douwen's nodec space; [audited closure transfer](solved/m1414/NodecTransfer.lean). |
| [m1451](solved/m1451/README.md) — total hyperbolic volume of Cantor complements | Negative: independent finite clopen separator proof excludes a finite cusp exhaustion without invoking identification of the end space; classical cusp theorem credited. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166251531). |
| [m1452](solved/m1452/README.md) — Ch. 62 Q11 first clause: different dimensions of rigid Cantor sets | Affirmative in ZFC; every rigid ambient class in R³ realizes all dimensions in [1,3]. [Written proof and audited dimension kernel](solved/m1452/README.md). |
| [m1453](solved/m1453/README.md) — Ch. 62 Q11 second clause: dimensional detection of rigidity | Exact global dimension spectrum: below 1 excludes rigidity; every s in [1,3] occurs both rigidly and nonrigidly, even among wild sets. [Written proof and audited dimension kernel](solved/m1452/README.md). |
| [m1454](solved/m1454/README.md) — Ch. 62 Q12: minimum dimension of rigid Cantor sets | Affirmative in ZFC; minimum 1 in R³, attained by ambient realization. [Written proof and audited dimension kernel](solved/m1452/README.md). |
| [m1455](solved/m1455/README.md) — Ch. 62 Q13 first clause: different genus, same Hausdorff dimension | Affirmative in ZFC; genus-one and genus-two examples both have ambient images of dimension 1. [Written proof and audited dimension kernel](solved/m1452/README.md). |
| [m1456](solved/m1456/README.md) — Ch. 62 Q13 second clause: relationship of genus and dimension | Exact global spectrum for each realized genus in R³: [0,3] for genus zero, [1,3] for positive genus, including infinite genus. [Written proof and audited dimension kernel](solved/m1452/README.md). |
| [m1198](solved/m1198/README.md) | Ch. 53 Problem 7(l). Internal cardinal invariant for locally convex spaces: finite-vector tests on pointwise bounded, pointwise closed families of continuous linear forms recover compact tightness. |
| [m1199](solved/m1199/README.md) | Ch. 53 Problem 8(w). The same intrinsic finite-vector-test invariant works for weak linear topological spaces. |
| [m1461](solved/m1461/README.md) — Ch. 63 Q1.3, separable continuous function universals | Exact iff criterion via countably many continuous functions and compatible finite local uniform tests; canonical subspace of beta N. [Independent Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166854260/job/151248276431). |
| [m1463](solved/m1463/README.md) — Ch. 63 Q1.5, compact × second-countable zero-set universal | Affirmative in ZFC: compact uniform slices and countably many open oscillation regions give a sigma-locally finite base. Three Lean kernels and one focused independent detector replay (49166130578). [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166130578). |
| [m1464](solved/m1464/README.md) — Ch. 63 Q1.6, Lindelöf–Sigma zero-set universals | Exact intrinsic iff criterion using a countable family of local oscillation tests on bounded continuous functions; reconstruct a closed subspace of a compact cube times a second-countable index space. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49167430213). |
| [m1474](solved/m1474/README.md) — Ch. 63 Q2.4, embeddability orders in Polish spaces | Structural ZFC answer: hereditary powerset realization in every continuum-sized subspace of a Polish space; Cantor-free cofinality exceeds the continuum; no coatom below the Cantor class. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49170414133). |
| [m1476](solved/m1476/README.md) — Ch. 63 Q2.6, restricted families of representatives on the real line | Affirmative geometric answer in ZFC: a fixed Hausdorff-dimension-zero Cantor carrier plus one interval preserves the entire embeddability quotient; Borel-only representations are impossible in general. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49168756461). |
| [m1510](solved/m1510/README.md) — Ch. 65 Problem 3.1 | Affirmative in ZFC: finite binary observation recovery in compact fibres gives a continuous surjective factor over the interval. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637); Gutev–Valov (2009) credited. |
| [m1511](solved/m1511/README.md) — Ch. 65 Problem 3.2 | Affirmative in ZFC: a uniformly convergent binary series gives a continuous function surjective on every compact perfect fibre. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637); Gutev–Valov (2009) credited. |
| [m1523](solved/m1523/README.md) — Ch. 65 Problem 5.5 | Equivalent to the Suslin Hypothesis: project countable-frontier verification of the published ray compactification counterexample, with the published metrizability theorem for the affirmative direction. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49201285687); credited reconstruction, no priority claim. |
| [m1542](solved/m1542/README.md) — Ch. 66 Q1.15 | Affirmative in ZFC: rectangular cofinal accumulation recovers pseudocompactness of the mixed product, then the Stone–Čech dimension inequality applies. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49195162662); credited classical inputs. |
| [m1566](solved/m1566/README.md) — Ch. 66 Q4.1 | Negative in ZFC for lambda-spaces; the universal cardinal-restricted alternative is equivalent to b = aleph_1. Explicit eventual-growth chain and perfect-set obstruction. Reznichenko (2008) credited. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49311578608). |
| [m1567](solved/m1567/README.md) — Ch. 66 Q4.2 | Affirmative in ZFC: finite and countable productivity and multiplication by Polish spaces using the same Polish-domain characterization. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49311578608). |
| [m1583](solved/m1583/README.md) | Exact compact-lift characterization by sequence neighborhoods, via a compact remainder argument and the universal sum of convergent sequences. |
| [m1585](solved/m1585/README.md) — Ch. 68 Q5, connected k-spaces | Negative in ZFC: the countable real product is not sigma-compact; a connected locally compact paracompact source is. [Audited diagonal obstruction](solved/m1585/SigmaObstruction.lean). |
| [m1590](solved/m1590/README.md) — Ch. 68 Q10, strong Sigma-star products | Affirmative in ZFC: vertical interval traces and compact carrier recovery; [Lean kernel](solved/m1590/VerticalTraces.lean). |
| [m1591](solved/m1591/README.md) — Ch. 68 Q11, open compact images of aleph-zero spaces | Negative in ZFC: finite-fibre thickening of a binary-tree fan; [Lean kernel](solved/m1591/FiniteFibres.lean). |
| [m1593](solved/m1593/README.md) — Ch. 68 Q13, sigma-CF quasi-bases | Affirmative in ZFC: compact-trace diagonal recovers a sigma-CF open base; [Lean kernel](solved/m1593/TraceDiagonal.lean). |
| [m1597](solved/m1597/README.md) — fixed point indices | Negative for general periodicity by the project's direct polar-map counterexample and winding-degree computation; full sequence classification credited to Hernández-Corbato–Ruiz del Portal (2015). Written argument. |
| [m1603](solved/m1603/README.md) | Q10. Both movable and nonmovable Hausdorff limits occur with the same homotopy types, by attaching lifted arcs. Written proof with Lean kernel. |
| [m1605](solved/m1605/README.md) | Q12. Negative. A Boolean group can have a discontinuous character although every strict refinement makes all characters continuous. Written proof with Lean kernel. |
| [m1606](solved/m1606/README.md) | Q13. Intrinsic characterization by signed norm matrices and two well-founded trees on dense traces. Written proof with Lean kernel. |

### Exact project answers to individual clauses (not counted as full numbered resolutions)

- [m143 — literal printed-extract variant](solved/m143/README.md#edition-and-notation-control): independent negative finite-carrier variant from m129; canonical draft answer remains literature-only. No duplicate count.

Additional project subcase proofs (not counted): [m1472–m1473, universality transfer and quotient obstruction](research/M1472-M1473-Transfer.md); [m1475, higher-cardinal Hausdorff representation](research/M1475/README.md), with [audited closed-graph kernels](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173244200).

| Book question | Proved result |
|---|---|
| [m1477](solved/m1477/README.md) — Ch. 63 Q2.7, bottleneck cross sections | Exact unrestricted minimum five; exact countably infinite bottleneck number three. For arbitrary infinite cardinality, general and conditional lower bounds are proved; the exact uncountable-cardinal values remain undetermined. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49169731353). |
| [m1495](solved/m1495/README.md) — Ch. 63 Q4.3, finite nonisolated remainder | Exact finite-defect criterion and classification modulo finite differences; finite-group actions always admit invariant compact Hausdorff topologies. [Kernel and detector audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173238870). Not a full marginal classification. |

## Solutions from the literature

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
| [m1598](solved/m1598/README.md) — Ch. 69 Problem 5 | Periodic in dimension three for isolated invariant fixed points; arbitrary Dold sequences in dimensions at least three without invariant isolation. Published results with a project Lean audit of product iteration and isolation. |
| [m1604](solved/m1604/README.md) — Ch. 69 Q11 — Coarse equivalence of countable abelian torsion groups | Two classes if finite groups are included: finite groups and countably infinite groups. Banakh–Zarichnyi (2011), Corollary 8. |

[Index of our solutions](solved/ours/README.md) · [Index of solutions from the literature](solved/previous/README.md).

The remaining questions are not necessarily open: their status still needs review. Malykhin's independence result is listed separately from affirmative or negative answers in ZFC.

## Mathematical Bridge Detector

Find Mathlib lemmas for a concrete Lean goal, inspect a missing premise, or test whether a reformulation loses information. In the frontier runner, `by show_term bridge_discover` selects Mathlib rules automatically; `--frontier-report` shows where a candidate route stops.

[User guide: setup, commands, examples and proof replay](research/BRIDGE-DETECTOR-GUIDE.md) · [Detector branch](https://github.com/luiscnoguera/Topology-Open-Problems/tree/research-astra-bridge-next) · [Pinned revision](https://github.com/luiscnoguera/Topology-Open-Problems/commit/16f177aeb6c95e46960547de080a3ec3c0bcb098)

## Research index

- [Partial results and proof dependencies](research/PARTIAL-RESULTS.md): proved cases, intermediate theorems, obstructions and the exact remaining steps, organized by problem.
- [Reusable proof tools](research/PROOF-TOOLS.md) · [Problem registry](PROBLEMS.md) · [Methodology](METHODOLOGY.md).
- [Research archive](https://github.com/luiscnoguera/Topology-Open-Problems/tree/archive/main-research-2026-12-14): historical research notes, experiments, datasets, and regression tests.
