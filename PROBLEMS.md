# Problem registry — initial literature audit

Audit date: 2026-12-09. Source: [Pearl, Open Problems in Topology II (2007)](https://www.sciencedirect.com/book/9780444522085/open-problems-in-topology-ii). Descriptions are short original paraphrases, not transcriptions. IDs beginning P are book-wide numbers where verified. Chapter-qualified labels are local registry IDs, not asserted book numbers.

| ID | Book location | Problem in brief | Status | Evidence |
|---|---|---|---|---|
| P995 | Book-wide number confirmed by solution paper; chapter locator to be checked | Equivariant compactifications of the rationals: uniqueness versus dimension constraints | SOLVED-ZFC (negative) | [Archive](solved/P995/README.md); [van Mill, 2009](https://doi.org/10.1007/s00605-008-0024-8) |
| P1002 | Ch. 60, Lviv seminar | Realize every countable ordinal as a transfinite asymptotic dimension | SOLVED-ZFC (positive) | [Archive](solved/P1002/README.md); [Wu, Zhu, Radul, 2022](https://doi.org/10.1016/j.topol.2022.108135) |
| P1003 | Ch. 60, Lviv seminar | Product preservation of asymptotic property C | SOLVED-ZFC (positive); INTERNAL-FORMAL-PROOF-VERIFIED | [Archive](solved/P1003/README.md); [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48375985110); [Bell, Nagórko, 2018, Thm 1.1](https://doi.org/10.2140/agt.2018.18.221) |
| C23-MALYKHIN | Ch. 23, metrization of Fréchet groups | Existence of a separable nonmetrizable Fréchet–Urysohn topological group | INDEPENDENT-ZFC | [Archive](solved/C23-MALYKHIN/README.md); [Hrušák, Ramos-García, 2014](https://doi.org/10.1016/j.aim.2014.05.009); [2022 confirmation](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/invariant-ideal-axiom/2476CB7A112975F78C2CB2355600D2C0) |
| C10-D / C13-Q1 | Ch. 10, local Problem 14; Ch. 13, Question 1 (hereditary variant) | Whether regular Lindelöf (respectively regular hereditarily Lindelöf) spaces are D-spaces | PRELIMINARY-CONDITIONAL | [Tsaban, 2026-09-07](https://arxiv.org/abs/2609.08039), diamond principle; author explicitly requests independent checking |
| C18-EFIMOV | Ch. 18; Ch. 10 local Problem 1 | Existence in ZFC of an Efimov compactum | OPEN-IN-REVIEWED-LITERATURE; conditional examples known | [Hart, ch. 18](https://www.sciencedirect.com/science/article/pii/B9780444522085500181); [2025–26 seminar](https://piotrkoszmider.github.io/seminar/) |
| P1004 | Ch. 60, Lviv seminar | Uniform countable ordinal bound for product trasdim when both factors have trasdim at most a prescribed countable ordinal | INTERNAL-FORMAL-PROOF-VERIFIED (affirmative); LITERATURE-STATUS-UNVERIFIED | [Original chapter](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar); [archived proof and Lean](solved/P1004/README.md); [main CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183); awaiting independent review and prior-art assessment |
| P1001 | Ch. 60, Lviv (accessible version) | Union inequality for asymptotic large inductive dimension asInd | STATUS-UNVERIFIED | [Source](https://doi.org/10.4064/cm106-1-5); Saturation and comparison with asdim; needs a Higson separator bridge |
| P1005 | Ch. 60, Lviv (accessible version) | Compare asymptotic Dind and other asymptotic dimensions | STATUS-UNVERIFIED | [Source](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar); Corona cover certificates; definitions require further audit |
| P1006 (LVIV-NAGATA) | Ch. 60, Lviv (accessible version) | Coarse equivalence to a proper Nagata N2_n metric | EXTERNAL-PROOF-LOCATED; INTERNAL-FORMAL-PROOF-VERIFIED; NUMBERING-CROSSWALK-PENDING | [Source](https://arxiv.org/abs/0812.1641); [Archived proof and Lean](solved/P1006/README.md); [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663) |
| P1007 | Ch. 60, Lviv (accessible version) | Metric characterization of finite asymptotic dimension | EXTERNAL-CHARACTERIZATION-LOCATED; INTERNAL-FORMAL-PROOF-VERIFIED (coarse interpretation); PRINTED-NUMBERING-PENDING | [Source](https://arxiv.org/abs/1309.2775); Sawicki prior art; [alternative integer metric proof](solved/P1007/README.md); [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380853882); original topology not asserted |
| P1008 | Ch. 60, Lviv (accessible version) | Linear extension of metrics to invariant metrics on a free topological group | STATUS-UNVERIFIED | [Source](https://arxiv.org/abs/1202.1381); Metric cone, equivariance, group actions; don't identify with compact-group result |
| P1009 | Ch. 60, Lviv (accessible version) | Continuous linear extension of Lipschitz pseudometrics on closed subsets of compact metric spaces | SOLVED-ZFC (negative) | [Source](https://doi.org/10.5486/pmd.2012.4913); Repovs–Zarichnyi (2012), Theorem 4.1; reconstruction pending |
| P1010 | Ch. 60, Lviv (accessible version) | Compare Lipschitz function and pseudometric extension constants | EQUALITY-CONJECTURE-REFUTED-IN-LEAN; GENERAL-COMPARISON-UNRESOLVED; PRIORITY-UNVERIFIED | [Source](https://arxiv.org/abs/1207.2952); [Exact simplex counterexample (lambda=1, Lambda=15/14)](solved/derived/P1010Equality/README.md); [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48395155343) |
| P1011 | Ch. 60, Lviv (accessible version) | Transfer topological properties of compact inverse semigroups from Clifford/semilattice pieces | STATUS-UNVERIFIED | [Source](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar); Investigate fibers and decompositions; four subquestions must be separated |
| P1012 | Ch. 60, Lviv | Countably compact WAC space not AC | INTERNAL-FORMAL-PROOF-VERIFIED (affirmative); LITERATURE-STATUS-UNVERIFIED | [Proof and Lean](solved/P1012/README.md); [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48410176338) |

The P995 number and negative resolution are established by the original research article, but the book chapter needs direct confirmation. The D-space numbering follows Tsaban's reference to the published chapter; some earlier survey drafts use different local numbering.

## Early-chapter crosswalk (chapter 1, Bennett–Lutzer)

Numbers checked against the printed marginal numbering in the publisher preview. These rows are research leads, not a claim of current openness.

| ID | Chapter question | Topic | Status |
|---|---|---|---|
| P1–P3 | Q1 | Perfect GO-spaces, local density and metrizability | Literature audit pending |
| P4–P6 | Q3–Q5 | Cleavability and divisibility | Literature audit pending |
| P7–P9 | Q6–Q7 | Compact spaces cleavable over ordered spaces | Literature audit pending |
| P10 | Q8(1) | Perfect mL GO separable? | Equivalent to SH; [archive](solved/P10/README.md) |
| P11 | Q8(2) | Hereditarily mL GO separable? | Equivalent to SH; [archive](solved/P11/README.md) |
| P12 | Q8(3) | Compact hereditarily mL Souslin line if Souslin line exists? | Affirmative implication in ZFC; [archive](solved/P12/README.md) |
| P13 | Q8(4) | Non-mL Souslin line? | SOLVED-ZFC (negative); [archive](solved/P13/README.md) |
| P14 | Q9 | Subspace of perfect mL GO is mL? | SOLVED-ZFC (affirmative); [archive](solved/P14/README.md) |
| P15 | Q10 | Monotone covering properties | SOLVED-ZFC (Negative); [Gruenhage (2008)](https://webhome.auburn.edu/~gruengf/papers/monocomp2.pdf); [archive](solved/P15/README.md) |
| P16 | Q10 | Monotone covering properties | SOLVED-ZFC (Affirmative); [Gruenhage (2008)](https://webhome.auburn.edu/~gruengf/papers/monocomp2.pdf); [archive](solved/P16/README.md) |
| P17 | Q10 | Monotone covering properties | SOLVED-ZFC (Affirmative); [Gruenhage (2008)](https://webhome.auburn.edu/~gruengf/papers/monocomp2.pdf); [archive](solved/P17/README.md) |
| P18 | Q11(a) | Separability from a dense Lindelöf off-diagonal subspace | INTERNAL-FORMAL-PROOF-VERIFIED (negative); priority unverified; [proof](solved/P18/README.md); [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48415253712) |
| P19 | Q11(b) | Can a Souslin space have a dense Lindelöf off-diagonal subspace? | INTERNAL-FORMAL-PROOF-VERIFIED (negative); priority unverified; [proof](solved/P19/README.md); [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48414336678) |
| P20 | Q12 | Lindelöf nonmetrizable LOTS with countable rectangular off-diagonal cover | INTERNAL-FORMAL-PROOF-VERIFIED (affirmative in ZFC); published ingredients, priority unverified; [proof](solved/P20/README.md); [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438080252) |
| P22 | Q13 (second) | Souslin space hereditarily paracompact off the diagonal | Equivalent to existence of a Souslin tree (relative independence); published Proposition 4.3; [archive](solved/P22/README.md); partial Lean reconstruction CI 48446470147 |
| P23–P25 | Q14–Q16 | Domain representation, compact subsets, Hahn–Mazurkiewicz | Partial reductions; literature audit pending |
| P26 | Q17 | Hereditary weak perfection of GO-spaces | INTERNAL-FORMAL-PROOF-VERIFIED (affirmative); [archive](solved/P26/README.md), [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888); priority unverified |
| P27–P29 | Q18–Q19 | Small diagonal, branch-space representations | Partial reductions; literature audit pending |
| P30 | Q20 (first) | Lindelöf Aronszajn line with no Souslin subline | SOLVED-ZFC (affirmative; published existence + verified reduction); [archive](solved/P30/README.md) |
| P31 | Q20 (second) | Full-height Souslin subtree by pruning | INTERNAL-FORMAL-PROOF-VERIFIED (structural theorem; written crosswalk); [archive](solved/P31/README.md) |
| P32 | Q21 | Metrizability of a LOTS with sigma-closed-discrete dense set and wcU function | SOLVED-ZFC (affirmative, van Wouwe 1979 + Gruenhage–Zenor 2009); separable case Lean verified; [archive](solved/P32/README.md) |

## Status rules

SOLVED-ZFC: a published theorem or counterexample matches the problem. INDEPENDENT-ZFC: both sides have relative-consistency evidence; not a proof of either side in ZFC. CONDITIONAL: proof under an extra axiom only. PRELIMINARY: announcement or preprint with a material verification caveat. OPEN-IN-REVIEWED-LITERATURE: a dated credible source reports the question remains open; not a guarantee no later solution exists. STATUS-UNVERIFIED: no conclusion yet. CANDIDATE-PROOF: a local mathematical argument is available but has not yet passed independent or formal verification; the literature status may remain unknown. INTERNAL-PROOF-CANDIDATE: a written repository argument has been supplied but has not been independently verified and is not counted as an established solution. INTERNAL-FORMAL-PROOF-VERIFIED: an explicit theorem and its proof have passed Lean, with the mathematical statement crosswalk documented; independent review and priority research remain separate. Lean verification is recorded independently of literature status.

## Coverage

This first pass does not audit all 70 chapters. Parts 2 and 9 are represented by selected research leads, alongside P995 and related topological algebra results; the other parts remain to be reviewed. No total count of open or solved problems in the whole book is asserted. See the [publisher's chapter index](https://shop.elsevier.com/books/open-problems-in-topology-ii/pearl/978-0-444-52208-5) and the [audit protocol](literature/REFERENCES.md).

[Detailed new inventory and extraction priorities](research/lviv-numbered-inventory.md).

## Provenance

[Project-developed complete proof](solved/ours/README.md): P1004 (priority unverified). [Previously published solutions and independence results](solved/previous/README.md): P1003, P1006, P1007, P1002, P995, P1009 and Malykhin. Formal reconstruction is not a novelty claim. Derived results have separate scope and provenance.

**P1008 vector variant:** project-developed negative proof, [verified archive](solved/derived/P1008Vector/README.md); priority unverified. Nonabelian left-invariant version remains unresolved in this project.

**P1008 left-invariant case:** [verified abstract free-group construction](solved/derived/LeftWordCost/README.md) gives a positive finite discrete case and proves discontinuity of this operator on nondiscrete generator spaces. The general compact metrizable case remains unresolved here.

**P1011(c):** [verified countable-idempotent special case](solved/derived/InverseFiber/README.md). General Lawson separable-semilattice case remains unresolved here. [Verified fiber-observation transfer](solved/derived/FiberObservation/README.md) weakens openness to nonempty interior of images of nonempty open sets.

**P1012:** [verified compact approximation reduction](solved/derived/CompactApprox/README.md). In weak AC-spaces, AC is equivalent to idempotence; omega-bounded spaces with countably tight compact subspaces cannot be counterexamples. Concrete counterexample now verified in [P1012](solved/P1012/README.md).

## Chapter 2 — star-covering crosswalk

| ID | Question | Status |
|---|---|---|
| P34 | CCC pseudocompact space failing 2-starcompactness | [Dense countably compact subspaces excluded in Lean](solved/derived/RelationalCertificates/README.md); general status unverified |
| P35 | Pseudocompact group failing 2-starcompactness | Same obstruction; general status unverified |

P20: CCC counterexamples excluded in Lean; complete affirmative construction now archived in [P20](solved/P20/README.md).

P20: integrated ZFC proof verified and archived; both separate obligations discharged.

**P1011(c), source orbit refinement:** [six verified lemmas](solved/derived/SourceOrbits/README.md) remove the assumption of openness of the full pair projection, but countable lower approximation and target orbit separability remain obligations for the original general question.

**P1011(c), compact second-countable Lawson model:** [integrated verified special case](solved/derived/SourceOrbits/README.md), CI 48444425452. The full separable and hereditary variants are not closed; the actual idempotent subtype crosswalk now verified in CI 48445401606.

**P1012, derived map invariance:** [WAC perfect-map and AC finite-fiber perfect-map equivalences](solved/derived/CompactApprox/README.md), CI 48444050145 and 48444563689. Original numbered solution unchanged.

**P22 follow-on:** clopen countable-component decomposition verified, CI 48448053441. **P34/P35:** feeble compactness + countable first-star domination implies finite double-star domination, CI 48448053441; general questions remain unresolved here.

**P31:** affirmative implication by full-height interior-cone pruning. [Complete written argument and verified structural theorem](solved/P31/README.md), CI 48450199318. Original tree/ordinal crosswalk written, not separately formalized; priority and independent review pending.

**P30:** affirmative using Todorčević (1995), Theorems 6 and 8. Chain-cover obstruction and gamma-to-Lindelöf verified [CI 48452236510](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48452236510); published construction not formalized. **P26:** open/closed inheritance and dense trace criterion verified. **P34/P35:** feebly compact spaces are 3-starcompact; finite crossings suffice for 2-starcompactness. General questions remain unresolved.

P10–P14: [shared literature-based proof and eleven verified structural reductions](solved/derived/RelationalCertificates/MonotoneCovering.md), Gruenhage (2008), Thm 5.1. Formal import boundary explicit. P21: the Lindelöf LOTS special case follows from Bennett–Lutzer, *Off-Diagonal Metrization Theorems*, Proposition 2.6, even without hereditary paracompactness; general P21 unresolved here.

**P14 integrated reduction:** CI 48454413055 green, with explicit literature input. **P26 necessary condition:** every weakly perfect GO-space is first-countable; same CI. General P26 unresolved.

**P52:** [negative in ZFC by prior literature](solved/P52/README.md). Song (2003) constructs discretely star-Lindelöf (a)-spaces of arbitrarily large extent (primary journal abstract item 2); existence construction not formalized. **P21:** point-countable convex separation and local-base gluing verified, CI 48455734348; general question unresolved. **P26:** disjoint G-delta gluing and discrete-trace sufficient condition verified, CI 48456346834; general question unresolved. **D-space problem:** D invariant under perfect surjections with T1 domain, and preserved by continuous closed surjections; CI 48455994841, not full D-space solution.

**Star/extent reductions:** CI 48456719340 green. Collectionwise Hausdorff star-Lindelöf spaces have countable extent by disjoint open expansion. D plus countable extent implies Lindelöf. (a) plus separability or countable extent implies discretely star-Lindelöf. Continuous closed surjections preserve discrete star-Lindelöf and preserve (a) with dense-lift hypothesis. P36–41 remain unresolved here; P52 elementary implication verified.

**P38:** exact separable Tychonoff host characterization (weight <= continuum), written cube crosswalk and [five verified structural lemmas](solved/derived/FiberKernel/README.md), CI 48457937593. General star-Lindelof hosts and P39 normal version unresolved. **P26:** compact-carrier G-delta synchronization, point-finite gluing and meager countable pi-base selection verified, CI 48458698678; prior published Lemmas 2.1–2.2 translated into our witness framework. General hereditary question unresolved.

**P34/P35:** any proposed Tychonoff pseudocompact non-2-starcompact example must have uncountable extent, by countable extent -> discretely star-Lindelof (CI 48459011983) and earlier feeble countable-star compression (CI 48448053441). Neither (a) nor separability is needed for the countable extent implication. General problems remain unresolved. P36–41 consistent normal examples do not give a ZFC construction.

**P26 further weakening:** countably compact active-index fibers with closed decreasing tests suffice for G-delta gluing; exact countable-cover/finite-consistency equivalence verified CI 48459265519. General heredity remains unresolved.

**P1012 follow-on:** exact product classification: Hausdorff Y preserves AC in all Hausdorff AC products iff Y is discrete, tested by Cone Y × Y; compact Y iff finite. CI 48460724096, archived CompactApprox. Original P1012 unchanged. **P26:** weak perfection preserved by continuous open finite-to-one surjections, no closedness premise, CI 48460465048; general hereditary problem unresolved.

**P38 exact reformulation:** existence of a closed Tychonoff star-Lindelof extension is equivalent to existence of an embedding in a compact Hausdorff carrier with RelativeStar of its image. Seven structural theorems verified CI 48461133601; compactification and convergent sequence choice are written crosswalk. General existence/classification and P39 normality unresolved.

**P26 — final status (supersedes all earlier unresolved notes):** complete affirmative proof, `OrderedCategory.P26_hereditary`, [CI 48463471888](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888), [written proof and exact scope](solved/P26/README.md). Arbitrary subspace, no additional mathematical hypotheses; formal convex basis and T1 are supplied by the standard GO definition. Independent review and literature priority pending.

**P29 — complete written characterization, verified abstract core:** [proof](solved/P29/README.md), CI 48466298369. For nonempty subsets of R, countable-tree branch order representability iff deleting a countable subset leaves an ambient G-delta. Both carrier necessity and partition sufficiency formalized; tree/lex order bridge written, additional Lean verification in progress. P28 remains distinct. Priority and external review pending.

**P29 — final integrated verification:** INTERNAL-FORMAL-PROOF-VERIFIED, [CI 48476586732](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732). Integrated theorem `BranchCategory.P29_ordered_tree_iff`: CI 48476586732 SUCCESS, job 148913523758, branch commit 0edc181209053e0ca206b13e134b2ae7761c261b, exact blob c14e12be118f7cfe2034c7da6e173c5d7c931b60, archived main 1c8b570880b2a946d578def329358f99abe33cb3. Arbitrary tree necessity bridge CI 48471052394 SUCCESS, job 148895059253, main a9013f81a985351d9747ebd8f03aa02aefbfd722. Total 22 P29-related audits (including P28_uncountable_case in final three), standard axioms only. OrderedTree has well-founded strict predecessor relation, linearly ordered predecessors, asymmetric/transitive comparisons total on siblings; the family of sibling orders extends to a relation by comparing only nodes with equal predecessor sets. OrderedRepresentation is a bijection with maximal chains preserving and reflecting strict lexicographic order. Nonempty A; empty tree convention recorded separately. Priority independent review pending.

**P28 — exact height-two criterion:** six standard-axiom audits, [CI 48477458303](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48477458303), archived main e54668a090af3f4b42c9ae4ffaa472c21ac93fae. For a monotone quotient, both index and every fiber must avoid an order copy of A; this is necessary and sufficient for the associated height-two representation. Uncountable P29 case also verified. General classification not solved.

**P28 — arbitrary grafting:** seven further audited theorems, CI 48480162033. Local trees may have fibers containing copies of A; only the quotient and local sibling sets must avoid A. General classification still open.

**P27 — affirmative written proof with verified central transfer:** [proof and scope](solved/P27/README.md). [CI 48480162033](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48480162033) SUCCESS, job 148925482191, branch commit 284d0bc59af2054a0a003ccdf74c772afc658c0c, blob d04e4c5dbc784e2da3b17124c4f94cd656c5d0a1, main archive ca72e3e560d4f702c812079a619fe9131d8708e3. All fourteen new audits standard axioms only; 172 printed axiom audits across the file. The theorem DiagonalRepair.P27_order_topology transfers both small diagonal and Lindelöf to the order topology. Classical 1997 and 1971 metrization results finish the proof. Not full Lean original problem verification. Prior-art attribution from 1999 conflicts with the exact question still appearing in 2002/2007, so priority unverified.

**P35 — written negative answer, verified product theorem:** [proof and scope](solved/P35/README.md). CI 48485220106 SUCCESS, nine clean standard-axiom audits. All Hausdorff pseudocompact groups are 2-starcompact by the product theorem plus Comfort–Ross and Grekas–Mercourakis (external classical dependencies). Not a complete internal Lean formalization of original group theorem. Priority and independent review pending. P34 remains unresolved in project.

**P1011(b), caso parcial:** [seis teoremas de transferencia CCC verificados](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48486752298), [documentación](solved/derived/SourceOrbits/README.md). Caso de semirretículo de idempotentes Lawson segundo numerable, con grupos maximales CCC. No se afirma solución general.

**P1011(a,c ordinaria):** [contraejemplo verificado](solved/P1011/README.md). P1011(a) and ordinary P1011(c): verified negative ZFC answers by the concrete compact inverse semigroup of five-element matrix units with singleton-supported off-diagonal elements. [CI 48490684882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882) SUCCESS, 17 standard-axiom audits, exact main archive 3c91ba487751d95c311dcf7d6365f1328d3f7e5e. Both CCC and separability of C fail to transfer to S, even with all maximal groups trivial and E separable Lawson. The hereditary (c) and general (b) remain unresolved here; (d) is addressed in the subsequent six-class counterexample. Priority independently unverified.

**P34 — compact lifting:** twelve verified audits, CI 48582027496, main archive 4322273b2bdec6540de4e4c961a721f480ada93b. Exact countably compact split criterion and skeletal product compactification exclusion; Tree's concrete output not CCC. General P34 unresolved.


**P1011(d) — negative ZFC answers for all six classes:** [written proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011d.md), [formal core CI 48587755082](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48587755082). Fragmentability, RN and countable-support embedding obstructions are checked in Lean; Eberlein, Gul'ko and Rosenthal class bridges remain written. The full numbered question remains partially open (general (b), hereditary (c)); priority not established.


## P28: order type omega excluded — verified

CI [48592686724](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48592686724), job 149316663374, commit 7a2ecc42e6e6eeadd5901dbb9bdeab5f732bb6b4, exact blob e4c38ea4ce0011db223e2cbc7206ae9ae6dcf2a1. All six Extremal audits standard axioms; two new theorems omega_forces_rightmost and P28_omega_obstruction. The previous 48591885661 and 48590846192 failures superseded. Publisher preview printed p.6 Q19 rechecked: it requests classification of real subsets under no-copy node orders, not a universal yes/no, so omega is a verified excluded order type, not a full resolution. Funk–Lutzer 2005 Proposition 4.8 already excludes Q; their Proposition 4.10 uses related extremal branch selection. No priority claim. The order-dual omega-star and broader classification are next.
