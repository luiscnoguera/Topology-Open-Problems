# Problem archive

Independence results are listed separately from answers in ZFC.

### Our solutions

The project developed and verified the Lean proofs for P1004, P1012, P19, and P18. P20 is a complete reconstruction from published results.

| Problem | Result | Lean status |
|---|---|---|
| [P10](P10/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). | [Affirmative direction and structural lemmas](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48470528125); converse uses the published theorem. |
| [P11](P11/README.md) | Equivalent to the Souslin hypothesis. Project reconstruction using Gruenhage (2008). | [Structural reductions](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453759493); the full equivalence is written. |
| [P18](P18/README.md) — off-diagonal separability | A compact lexicographic counterexample | [Verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48415253712) |
| [P19](P19/README.md) — Souslin spaces | Negative, using countable cuts off the diagonal | [Verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48414336678) |
| [P20](P20/README.md) — off-diagonal rectangular cover | Affirmative in ZFC, combining published results | [Verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438080252) |
| [P22](P22/README.md) | Equivalent to the existence of a Souslin tree. Project reconstruction of the published argument credited to Gruenhage. | [Refinement core](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48449352359); the branch-space construction is imported. |
| [P26](P26/README.md) — heredity of weak perfection | Affirmative in ZFC | [Verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888) |
| [P27 — small diagonal](P27/README.md) | Affirmative by transfer to the order topology | [Transfer verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48480162033); metrization follows from published results |
| [P29](P29/README.md) — countable trees | Characterization by a Gδ set and countably many exceptions | [Verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732), for nonempty sets |
| [P31 — Aronszajn trees](P31/README.md) | A Souslin subtree obtained by pruning to cones with interior | [Core proof verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48450199318); correspondence with the original statement proved in writing |
| [P35 — pseudocompact groups](P35/README.md) | Every Hausdorff pseudocompact group is 2-starcompact | [Main theorem verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485220106); application uses two published results |
| [P58 — classes closed under greatest splitting](P58-P59/README.md) | Exact description by class intervals with a hitting condition. [Proof in Lean](P58-P59/ClassRecovery.lean). | See linked proof and audit. |
| [P59 — class membership and admissibility](P58-P59/README.md) | Exact description by class intervals with an evaluation condition. [Proof in Lean](P58-P59/ClassRecovery.lean). | See linked proof and audit. |
| [P62–P63 — consonance detectors](P62-P63/README.md) | Characterization for domains with no separation assumptions | [Equivalence verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48608685669); the nonconsonance of ℚ is taken from the literature |
| [P65–P67](P65-P67/README.md) | Negative via a common target ℕ ⊔ S and a target-retract proof using a published base counterexample. | Written transfer. |
| [P70 — sufficient real-function conditions](P70/README.md) | Compact generation gives a sufficient condition for all three real properties asked for. [Proof in Lean](P70/P70Book.lean). | See linked proof and audit. |
| [P71](P71/README.md) | Alternative affirmative answer via the project’s sequential fan. | Written proof; [audited core](P72-P73/README.md). |
| [P74 — harmonicity and consonance](P74/README.md) | Exact target criterion for unrestricted domains and a single counterexample domain for all failing targets | [Integrated Lean proof](P74/Classification.lean) with [internal dissonance witness](P74/Witness.lean) and [audit](P74/axioms.txt) |
| [P76 — consonance](P76/README.md) | For a domain with a clopen basis, every nonindiscrete target detects consonance. A separate sufficient criterion uses sequential convergence of clopen masks. | [`sequential_consonant`](P76/MaskConvergence.lean#L355) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49083346831) |
| [P77 — concordance](P77-P78/README.md) | Exact corecompactness criterion and fixed-target rectangle obstruction | [P77_book](P77-P78/Domain.lean) · [audit](P77-P78/axioms.txt) |
| [P78 — harmonicity](P77-P78/README.md) | Exact compact neighborhood basis criterion and fixed-target rectangle obstruction | [P78_book](P77-P78/Domain.lean) · [audit](P77-P78/axioms.txt) |
| [P79 — real harmonicity](P79/README.md) | Full-scope characterization by a common source map satisfying both certificates. [Proof in Lean](P79/P79CommonPresentation.lean). | See linked proof and audit. |
| [P80 — real consonance](P80/README.md) | Full-scope characterization by return-patch maps. [Proof in Lean](P80/P80ReturnPatches.lean). | See linked proof and audit. |
| [P81 — real concordance](P81/README.md) | Full-scope map characterization by cover-and-color certificates | [`P81_cover_book`](P81/P81CoverBook.lean#L162) · [audit](P81/P81CoverBook-axioms.txt) |
| [Ch. 49, Q5.3](Ch49-Q5.3/README.md) | Complete reformulation of fidelity and persistence under incomplete prototype information | [Proof materials](Ch49-Q5.3/README.md#8-proof-materials) |
| [Ch. 49, Q5.5](Ch49-Q5.5/README.md) | Joint data/tolerance stability, exact failure radius and effective branch certificates; sharp adaptive reconstruction example | Written proof and Lean core; [materials](Ch49-Q5.5/README.md#appendix) |
| [P1003](P1003/README.md) | Alternative product proof via P1004’s ordinal obstruction calculus. | [Lean proof and audit](P1003/README.md). |
| [P1004](P1004/README.md) — products and transfinite dimension | An explicit uniform ordinal bound | [Verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183); independent review pending |
| [P1007](P1007/README.md) | Alternative coarse characterization of asymptotic dimension by an integer-valued metric. No preservation of the original topology is claimed. | [Lean proof and audit](P1007/README.md). |
| [P1011](P1011/README.md) — compact inverse semigroups | (a) no; [(b)](P1011/P1011b.md) yes, without assuming Lawson or metrizability of the maximal groups; [(c)](P1011/P1011c-hereditary.md) no, even in the hereditary variant; [(d)](P1011/P1011d.md) no for all six classes | Lean: [(a) and ordinary (c)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882), [(b)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48607032133), [hereditary (c)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48595673240). For [(d)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48587755082), the core is verified, and some classification steps have written proofs only. |
| [P1012](P1012/README.md) — WAC does not imply AC | A countably compact ordinal counterexample | [Verified](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48410176338) |

### Solutions from the literature

Lean reconstructions of known results are formalization contributions, not new solutions to the original questions.

| Problem | Result | Lean status |
|---|---|---|
| [P4 — separable metric cleavability](https://www.math.wm.edu/~lutzer/papers/BennettByerlyLutzer.pdf#page=9) | Bennett–Byerly–Lutzer, Proposition 4.1: cozero-divisibility characterization. | [Project order criterion](P4/README.md) |
| [P15](P15/README.md) — monotone covering properties | Negative, Gruenhage (2008) | Reconstruction pending |
| [P16](P16/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) | Reconstruction pending |
| [P17](P17/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) | Reconstruction pending |
| [P64](P64/README.md) | negative, Jordan (2012), discrete two-point target; published classification application, not a new solution. | See linked archive. |
| [P65–P67 — trivial concordance](https://doi.org/10.1016/j.topol.2011.12.010) | Negative by Jordan’s range-universality classification. | [Project transfer](P65-P67/README.md) |
| [C23-MALYKHIN](C23-MALYKHIN/README.md) — Fréchet groups | Independent of ZFC; not an affirmative answer in ZFC | Not formalized |
| [P71 — real-harmonic example](https://doi.org/10.1016/j.topol.2009.09.002) | Affirmative, Jordan (2010). | [Project fan proof](P71/README.md) |
| [P995](P995/README.md) — equivariant compactifications | Negative, van Mill (2009) | Reconstruction pending |
| [P1002](P1002/README.md) — realization of ordinals | Affirmative, Wu–Zhu–Radul (2022) | Reconstruction pending |
| [P1003](P1003/README.md) — asymptotic property C | Affirmative, Bell–Nagórko (2018) | [Reconstructed in Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48375985110) |
| [P1006](P1006/README.md) — proper Nagata metric | Affirmative, Higes–Mitra (2008); Lviv problem numbering | [Reconstructed in Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663) |
| [P1007](P1007/README.md) — metric characterization of asdim | Sawicki (2013), earlier result; alternative integer-valued characterization | [Verified in Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380853882) |
| [P1009](P1009/README.md) — extension of Lipschitz pseudometrics | Negative, Repovš–Zarichnyi (2012) | Reconstruction pending |

[Index of our solutions](ours/README.md) · [Index of solutions from the literature](previous/README.md).

[Verified derived results](derived/README.md) are not additional solved book problems. Published proofs are linked in each external problem's source guide, and missing formalizations are explicitly marked. Related unclassified results and preliminary announcements remain in [the registry](../PROBLEMS.md) and [literature](../literature/REFERENCES.md).

