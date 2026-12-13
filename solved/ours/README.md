# Our solutions

| Problem | Contribution | Verification |
|---|---|---|
| [P10](../P10/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). | [`P10_book`](../../research/lean-completion/MonotoneBook.lean) — both directions, conditional on Gruenhage (2008), Theorem 5.1; [clean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49136121759). |
| [P11](../P11/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). | [`P11_book`](../../research/lean-completion/MonotoneBook.lean) — both directions, conditional on Gruenhage (2008), Theorem 5.1; [clean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49136121759). |
| [P18](../P18/README.md) | A compact lexicographic counterexample | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48415253712) |
| [P19](../P19/README.md) | No dense Lindelöf off-diagonal subspace of a Souslin space | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48414336678) |
| [P20](../P20/README.md) | Affirmative in ZFC, combining two published results | [Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438080252) |
| [P22](../P22/README.md) | Equivalent to the existence of a Souslin tree. Project reconstruction of the published argument credited to Gruenhage. | [Refinement core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48449352359); the branch-space construction is imported. |
| [P23 — Scott domain for irrational Sorgenfrey line](../P23/README.md) | Affirmative in ZFC by ranked split intervals; complete written construction | [Endpoint-retention core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48940947955) |
| [P26](../P26/README.md) | Heredity of weak perfection in GO-spaces | [Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888) |
| [P27 — small diagonal](../P27/README.md) | Affirmative by transfer to the order topology | [Transfer verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48480162033); metrization follows from published results |
| [P29](../P29/README.md) | Characterization of representations by countable trees | [Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732) |
| [P31 — Aronszajn trees](../P31/README.md) | A Souslin subtree obtained by pruning to cones with interior | [Core proof verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48450199318); correspondence with the original statement proved in writing |
| [P35 — pseudocompact groups](../P35/README.md) | Every Hausdorff pseudocompact group is 2-starcompact | [Main theorem verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485220106); application uses two published results |
| [P49 — restricted Niemytzki planes](../P49/README.md) | Property (a) iff the real boundary is a Δ-set; complete written proof in ZFC | [Seven tangent-score and recovery declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48947639865) |
| [P53 — direct greatest splitting topology](../P53/README.md) | Complete description by finite centered rectangles and saturation closure; extracted corollary of P57/classical convergence | [Five Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48942388896) |
| [P54 — greatest splitting regularity](../P54-P55/README.md) | Negative in ZFC by the project's sequentialization bridge to Schröder's published counterexample (2009) | [Lean bridge audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48944401378) |
| [P55 — greatest splitting Tychonoffness](../P54-P55/README.md) | Negative in ZFC by the same transfer with a discrete target | [Shared Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48944401378) |
| [P56 — given-class test spaces](../P56/README.md) | Necessary and sufficient certificate characterization, both splitting and admissibility | [Lean P56_book](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48937090429); transfinite bound written |
| [P57 — universal test spaces](../P57/README.md) | Necessary and sufficient rectangle and centered-filter characterization | [Lean P57_book](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48937090429); transfinite bound written |
| [P58 — classes closed under greatest splitting](../P58-P59/README.md) | Exact description by class intervals with a hitting condition. [Proof in Lean](../P58-P59/ClassRecovery.lean). | See linked proof and audit. |
| [P59 — class membership and admissibility](../P58-P59/README.md) | Exact description by class intervals with an evaluation condition. [Proof in Lean](../P58-P59/ClassRecovery.lean). | See linked proof and audit. |
| [P62–P63 — consonance detectors](../P62-P63/README.md) | Characterization for domains with no separation assumptions | [Equivalence verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48608685669); the nonconsonance of ℚ is taken from the literature |
| [P68 — universal concordance detector](../P68/README.md) | Negative in ZFC: any fixed family of targets admits one simultaneous harmonic domain that fails self-concordance. [`familyCounterexample`](../P68/Detector.lean#L358). | See linked Lean theorem. |
| [P70 — sufficient real-function conditions](../P70/README.md) | Compact generation gives a sufficient condition for all three real properties asked for. [Proof in Lean](../P70/P70Book.lean). | See linked proof and audit. |
| [P72 — point-countable type](../P72-P73/README.md) | ZFC witness: the real-harmonic sequential fan has no compact neighborhood carrier of countable outer character at its vertex | Written proof; [Lean core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48995246123) |
| [P73 — q-spaces](../P72-P73/README.md) | ZFC witness: the same fan is not a q-space | Written proof; [Lean core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48995246123) |
| [P74 — harmonicity and consonance](../P74/README.md) | Z-harmonicity implies consonance for every domain exactly when Z contains a Sierpiński subspace. One domain witnesses every failure. [`classification`](../P74/Classification.lean#L12). | See linked Lean theorem. |
| [P76 — consonance](../P76/README.md) | For a domain with a clopen basis, every nonindiscrete target detects consonance. A separate sufficient criterion uses sequential convergence of clopen masks. [`sequential_consonant`](../P76/MaskConvergence.lean#L355). | See linked Lean theorem. |
| [P77 — concordance](../P77-P78/README.md) | For a Z-concordant domain, concordance is equivalent to corecompactness. [`P77_assuming`](../P77-P78/Domain.lean#L520). | See linked Lean theorem. |
| [P78 — harmonicity](../P77-P78/README.md) | For a Z-harmonic domain, harmonicity is equivalent to having a basis of compact neighborhoods at every point. [`P78_assuming`](../P77-P78/Domain.lean#L524). | See linked Lean theorem. |
| [P79 — real harmonicity](../P79/README.md) | Full-scope characterization by a common source map satisfying both certificates. [Proof in Lean](../P79/P79CommonPresentation.lean). | See linked proof and audit. |
| [P80 — real consonance](../P80/README.md) | Full-scope characterization by return-patch maps. [Proof in Lean](../P80/P80ReturnPatches.lean). | See linked proof and audit. |
| [P81 — real concordance](../P81/README.md) | Exact map characterization with no separation assumptions on the destination | [Integrated Lean theorem](../P81/P81CoverBook.lean#L162) · [audit](../P81/P81CoverBook-axioms.txt) |
| [P82 — compact-covering s-images](../P82-P83/P82-ESSENTIAL.md) | Affirmative in ZFC through point-countable essential covers and compact refinement | Complete written proof; [Lean core and independent review](../P82-P83/README.md) |
| [P83 — point-countable cs*-networks](../P82-P83/P83-COLUMNS.md) | Negative in ZFC via a Fréchet column space without any uncountable sequential fan subspace | Complete written proof; [Lean core and independent review](../P82-P83/README.md) |
| [Ch. 49, Q5.3](../Ch49-Q5.3/README.md) | Complete reformulation of fidelity and persistence under incomplete prototype information | [Proof materials](../Ch49-Q5.3/README.md#8-proof-materials) |
| [Ch. 49, Q5.5](../Ch49-Q5.5/README.md) | Joint data/tolerance stability, exact failure radius and effective branch certificates; sharp adaptive reconstruction example | Written proof and Lean core; [materials](../Ch49-Q5.5/README.md#appendix) |
| [P1004](../P1004/README.md) | An explicit ordinal bound developed in the project | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183) |
| [P1011](../P1011/README.md) — compact inverse semigroups | (a) no; [(b)](../P1011/P1011b.md) yes, without assuming Lawson or metrizability of the maximal groups; [(c)](../P1011/P1011c-hereditary.md) no, even in the hereditary variant; [(d)](../P1011/P1011d.md) no for all six classes | Lean: [(a) and ordinary (c)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882), [(b)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48607032133), [hereditary (c)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48595673240). For [(d)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48587755082), the core is verified, and some classification steps have written proofs only. |
| [P1012](../P1012/README.md) | An ordinal counterexample: WAC does not imply AC | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48410176338) |

[Derived results](../derived/README.md) are listed separately from complete solutions to problems in the book.

## Related conjectures resolved in the project

[Equality of extension constants, P1010 / Repovš–Zarichnyi Question 5.1](../derived/P1010Equality/README.md): negative, lambda=1 < Lambda=15/14, Lean verified. The original book question's general comparison remains unresolved. Independent review pending.

### Complete variants of questions (not counted as full numbered resolutions)

[P1008 vector-space variant](../derived/P1008Vector/README.md): negative proof verified in Lean. Original left-invariant group question remains unresolved here.
