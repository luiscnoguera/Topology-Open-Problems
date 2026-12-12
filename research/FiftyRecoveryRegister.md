# Fifty candidate checkpoint — recovery, not promotion

Base recovery SHA: 9f564e73568a810d4906ad7fbcdb8831bef71083. Detector/library SHA: f039e161c5c092927fab9f5154b41ff808fdf55d. Main at inspection: 2a541f863bc2a530321d2126f8b196db94dc71de.

The JSON register is the canonical single row per candidate. Statements are mathematical paraphrases, not quotations. P1–P92 were checked against the printed pages of the [publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf); P1001 against [the Lviv author-version Q1.1](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar), not the draft marginal 1001. The chapter assumptions and definitions in the book apply. No claim that all 50 have been exhaustively reviewed in the literature. 'statement-indexed' means statement and next route recorded, not solved or mathematically exhausted. 'partial' means a conditional or specialized recovery; 'complete-derived' is a full necessary-and-sufficient reformulation within the stated scope, with independent review still pending. No external closure claimed here. Refuted routes are separately identified in the proofs. No main update or counter change.

## Exact base audit

[Run 48952021108](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48952021108), at 9f564e73568a810d4906ad7fbcdb8831bef71083. Job logs inspected: ClassRecovery 150561251530 (8), SelectorRecovery 150561251157 (2), NetworkRecovery 150561251513 (2), FiberRecovery 150561251579 (2), SeparatorRecovery 150561251583 (2): all pass, standard axioms only. IsbellRecovery 150561251576 (unused/omitted referenced instance), TargetRecovery 150561251388 (elaboration and universe/type mismatch), IsolatedLiftRecovery 150561251438 (unused instance, unavailable compactness identifier), BoundaryKernel 150561251516 (API and type errors) fail. Do not use the failed files as certified theorems. This commit includes only the straightforward Isbell repair plus a new layer lemma; the other errors remain explicitly open.

## Detector protocol

FiftyDetectorRun.mjs loads the actual frozen text and rule detectors, runs the real compressed library catalogue in both lexical directions for all 50 rows, and retains raw hits and source locations. The frozen rule grammar can express only a few targets; unsupported goals remain unsupported. Even a proposed result requires manual verification of the object, quantifiers and hypothesis scope. The typed backward/forward rule search is not a universal theorem prover; lexical search is not implication search. The CI artifact records all 50 attempts; until the workflow succeeds, no execution claim is made. The research proof notes record actual manual chains, separate from machine retrieval. Runs 48989878966 and 48990285801 succeeded; 50 traces checked in the former. Run 48990285740 verified 20 declarations, including new LayerRecovery and repaired IsbellRecovery. Three modules failed at that revision; repairs in the next commit require a new audit.

## Next tasks

P48: one-hit transversals for closed traces of CP/normal Psi spaces; P50/P51: simultaneous star coverage of compact fibers from arbitrary dense sets; P82/P83: derive compact refinements/point-countable closed network; P92: repair failed files, then force uniform lift or boundary control; P85–P91: obtain exact literature and derive the needed network layers, not assume them; P60: remove local pair shrink; P68/P69/P70/P72/P73/P74/P77–P81: distinguish the three topologies and build noncircular map certificates; P1–P9/P21/P24/P25: ordered construction and exact consistency principles; P33/P34/P36–P42: review original conditional examples and sharpness; P1001: compatible separators with controlled inductive dimension. P1144/Q5.6 untouched.



## Individual register (see JSON for machine queries)

| ID | Printed location | Status | Recovery route | First missing step |
|---|---|---|---|---|
| P48 | 12 Q11 | partial | SelectorRecovery; prior branch-family bridge; new layer reduction in FiftyRecoveryProofs.md; Batch08: CP repairs countably many exceptional arms; exact DSL iff property(a) on CP Psi; conditional countable partition gluing | Derive countable-exception selector/DSL from CP or normality, or refute |
| P50 | 12 Q13(a) | partial | FiberRecovery plus decreasing remainder-neighborhood chain obstruction for countably compact X; Batch08: Chain-free deleted-axis and clopen support-filter obstructions; co-countable-zero Sigma example | General characterization beyond paracompact positive regime and countably compact product obstructions |
| P51 | 12 Q13(b) | partial | Decreasing remainder-neighborhood chain yields cover and dense-set failure directly; projection necessity; Batch08: Chain-free support-filter/deleted-axis obstruction; concrete countably compact co-Sigma product fails | Derive obstruction from arbitrary noncompact ACC candidate or genuine positive noncompact example |
| P83 | 24 Q2 | partial | P82-P83 audited closed-network tail transfer | Construct a single closed point-countable k-network or a direct cs-star network; closure alone does not preserve countability. |
| P82 | 24 Q1 | partial | P82 finite labelled closed compact refinements certificate | Derive the refinements from the quotient and Frechet assumptions, without imposing extra separability. |
| P92 | 26 Q10 | partial | Finite boundary and finite lift bridges; isolated lift repair; Sakai 2006 open map is not closed; attached-sequence architecture obstruction; Batch08: Open perfect map lift to fixed point with countable relative pseudocharacter; dense set of possible lifts; Follow-up B: Dense local lift limits via arbitrary closed neighborhoods; finite hitting inference fails for crowded fibers; Sharp continuation: finite common-rank incidence iff actual finite lift transversal; same-map compact conditional example with dense nonclosed L(even) and full L(odd).; general closed-relative G_delta lift theorem removes compactness, including all countable fibers.; Variable-rank source representation exact; dominated countable support and Baire pi-window incidence sufficient; same-map realization of one-step sequential closure families; compact variant affirmative under PFA by Dow 6.3(iii).; Compact-source exact equivalence with ambient countable weak character of each fiber; source-only closed variable-rank envelopes separate each point off fiber.; Vietoris upper stationarity and saturated inner cores; one-point-per-external-fiber rank envelopes suffice; finite transport windows and transitive fiber-adapted weak bases; ZFC Alexandroff duplicate hyperspace and failed disjointization controls.; Nested finite-trace closed slices with sequentially covering images recover stationary envelopes; closed full selection under nested open coverage constraints; finite contact isolation on infinite-fiber stratum; synchronized windows and local transport.; residual surviving sequence and real rank prefix; compact WFC products; joint rank no-gain descent and binary-contact elimination of scattered competitors; tail-closure slice leakage. | Compact: construct countably many stationary exclusions among non-scattered residual competitors carrying the same binary contact tree, or nested ambient slices with genuine joint coverage and finite common trace. Joint-rank cofinality alone gives no gain; tail-union closure may leak into F_y. No original-scope closure. |
| P85 | 25 Q4 | partial | NetworkRecovery compact-finite HCP bridge; not a Lasnev conclusion; Follow-up B: exact HCP iff finite compact incidence matching for regular k-spaces | Construct a sigma-layered k-network with bounded compact matching in each layer using the original stratifiable/PC hypotheses; obtain Sakai primary full text |
| P84 | 25 Q3 | partial | Batch01: closed boundary restriction, perfect kernel, first-countable test, failed dense sampling, exact sequence closedness criterion | Construct countable-fiber metric presentation preserving universal accumulation of lifts |
| P86 | 26 Q5 | partial | NetworkRecovery supplies HCP for compact-finite families, conditional; Follow-up B: exact HCP iff finite compact incidence matching for regular k-spaces; Punctured repeated-label defect: high incidence D_n closed discrete, delete it to recover sigma-compact-finite network with singleton repairs.; closure of HCP proved, actual rank-splitting counterexample and S_omega1 obstruction to closed compact-finite replacement.; Persistent labels along compact trajectories give countable cofinal tail networks; closed T1 WFC trajectory presentation with explicit failure of Hausdorff separation. | Retain additional label information in lifts so limiting trajectory codes remain valid and incompatible copies have disjoint open neighborhoods; unlabelled all-lifts trajectory codes force non-Hausdorffness or collapse to one code per y. |
| P87 | 26 Q6 | partial | NetworkRecovery conditional HCP lemma | Extract compact-finite layers from the given stratification. |
| P88 | 26 Q7 | partial | Batch01: closure preserves local countability; compact metrizability, Lindelof regime, compact-finite and stratification tests | Obtain coherent sigma-locally finite refinements from k-semi-stratification |
| P89 | 26 Q8(1) | partial | Batch01: sequential reduction, closed cs-star family, conditional strong diagonal and countability tests | Derive finite-union sequential neighborhoods or closed fan; preserve local incidence |
| P90 | 26 Q8(2) | partial | NetworkRecovery preserves closure under its compact-finite premise | Convert k-network layers to weak bases before applying preservation. |
| P91 | 26 Q9 | partial | Audited all_weak_bases_iff_compactFrechet + closed restriction + Arhangelskii 2013 p.39 Problem 3; b=c-negative transfer (Abraham–Gorelic–Juhász, Lemma 1.4 / Theorem 1.5) | ZFC compact Hausdorff weakly first-countable non-first-countable existence; not resolved by conditional examples |
| P58 | 17 Q5 | complete-derived | ClassRecovery.P58_book, exact base audit; explicit class parametrization in FiftyRecoveryProofs.md | Both directions recovered; novelty and usefulness review pending, not promoted. |
| P59 | 17 Q6 | complete-derived | ClassRecovery.P59_book, exact base audit; explicit class interval in FiftyRecoveryProofs.md | Both directions recovered; book observation acknowledged; no promotion. |
| P60 | 17 Q7 | partial | IsbellRecovery failed compile; new conditional separation proof in FiftyRecoveryProofs.md; Batch08: Dual compact-grill and Scott-family separation; finite countertest to printed minmax/restriction inference | Recover local dual-family separation without extra premises or actual counterexample |
| P68 | 19 Q10 | partial | Prior P68GenericPoint.md excludes all T1 targets; P68-totally-disconnected.md excludes totally disconnected targets; target T0 observation in new written proof | Decide existence among remaining non-T1 targets; no universal conclusion |
| P69 | 19 Q11 | partial | Batch01: completion, closed-Q obstruction, Cantor selectors, hyperspace equivalence, game complement route | Construct non-F_sigma complement with k-cover game property in ZFC |
| P70 | 20 Q12 | complete-derived | Batch01: new written k-space/compact-parameter sequential compression gives metric-range harmonicity for k_omega; independent consonance/concordance conditions | No mathematical gap identified in written proof; independent review and exhaustive literature assessment pending |
| P72 | 20 Q13 | complete-written-audited-core | Batch02: explicit sequential fan and independent non-k countable-support example; k_omega, connected wedge, direct coordinate and compact-product routes | No mathematical gap identified in written proof; independent review and exhaustive literature assessment pending |
| P73 | 20 Q13 | complete-written-audited-core | Batch02: same explicit ZFC witnesses, no q-point via closed discrete transversals | No mathematical gap identified in written proof; independent review and exhaustive literature assessment pending |
| P74 | 20 Q14 | partial | Prior distinguishable-path detector; split-surjection card; extension via T0 quotients in FiftyRecoveryProofs.md | Assess original open-ended sufficient-conditions request; characterize remaining domain/target regimes. |
| P77 | 20 Q16(2) | partial | Prior P77MetricConcordance.md: metric-domain real-target transfer using Jordan 2010 abstract and explicit external premise | Extend beyond metrizable domains and targets retracting onto R; check exact literature hypotheses |
| P78 | 20 Q16(3) | partial | Batch02: separate equalities, retract target, observational domain quotient, compact parameter family, target-blind obstruction | Recover all-target concordance in genuinely noncorecompact regime |
| P79 | 20 Q17 | partial | Batch02: canonical compact presentations, closed function pullback, exact k_omega map subclass, biquotient obstruction, Hausdorff D-fixed-set certificate | Intrinsic class for all real-harmonic X including non-k/non-Hausdorff; quotient-only impossible |
| P80 | 20 Q17 | partial | Batch02: Q-covering iff for completely regular X by literature, generic-point counterexample, real reflection, finite source observations | Real-observation Q-covering analog for unrestricted X; exact hypotheses on reflection/lifts |
| P81 | 20 Q17 | partial | Batch03: open real-reflection equivalence, saturated-open quotient tests, product-quotient and Q-covering sufficient conditions, obstructions | Intrinsic map class for unrestricted non-k/nonregular concordant domains |
| P24 | 5 Q15 | partial | Batch03: missing cut cofinality, ordinal stabilization, compact exceptional skeleton, countable complementary gap profiles, exhaustion obstruction | Find local compact exceptional skeletons or finite-history strategy under original hypotheses |
| P25 | 5 Q16 | partial | Batch03: connected fibers of elementary-submodel quotient; separable case via Eisworth Thm2; directed monotone system, lexicographic failure | Construct coherent ordered continuum lifts at successor model stages |
| P1 | 3 Q1(1) | partial | Batch03: exact local-to-global density reduction; cardinal size bound, separable-fiber criterion, Souslin and large archvillain obstructions | Consistency theorem eliminating relevant bounded-density generalized Souslin obstructions |
| P2 | 3 Q1(2) | partial | Batch03: exact local-to-global and weight bound; P1 transfer, conditional tree specialization, Souslin obstruction | Consistency theorem eliminating nonmetric perfect GO-spaces with PC base of weight <=kappa |
| P3 | 3 Q2 | partial | Batch04: P1+Shi transfer; explicit closed split extension for sigma-CD exceptional sides; Sorgenfrey refutation; buffered clopen assembly; completion obstruction | Consistency or extension outside sigma-CD dense/side premises |
| P4 | 4 Q3 | partial | Bennett Byerly Lutzer 2001 Prop 4.1 cozero divisibility; generic equivalence not full answer | Exploit GO order to improve on known cozero formulation. |
| P5 | 4 Q4 | partial | Batch04: exact c(X)<=c sigma-disjoint separating-cover criterion; exact repeated second-countable sum capacity; interval incidence failure | Intrinsic coherent signature criterion for unrestricted GO-spaces |
| P6 | 4 Q5 | partial | Batch04: exact zero-dimensional repeated-component capacity; countable connected interval sum criterion via BBL; ordinal and monotonicity obstructions | Coordinate connected/disconnected pieces and profiles in arbitrary GO-space |
| P7 | 4 Q6 | partial | Batch04: finite-component and metric-target transfers; singleton fiber character; lex-order failure; diagonal collision criterion | Resolve low-incidence fibers/component quotient without imposing extra side data |
| P8 | 4 Q6 zero-dimensional case | partial | Batch04: exact Boolean-chain orderability criterion; countable refinement; clopen cleavage loss; cube counterexample; marked two-fiber cuts | Produce coherent clopen chain from arbitrary cleavage |
| P9 | 4 Q7 | partial | Batch05: Metric homogeneous target recovery including countable targets; connected and collision regimes | Recover same nonmetric target or low-incidence collision witnesses |
| P21 | 5 Q13 | partial | Batch05: Hereditarily paracompact and perfect; local Lindelof subclass and compact metrizability; projection incidence failure | Extract a point-countable separating family without local Lindelofness |
| P34 | 9 Q2 | partial | Batch05: Finite star budget compression; CCC gives 3 stars; dense countably compact carrier; greedy and extension obstruction | Construct cover defeating all finite repair centers or prove uniform two-star domination |
| P33 | 9 Q1 | partial | Batch05: Countable development intersection and locally separable regimes; all infinite Psi spaces refuted; b-bound and paracompact regime | ZFC control of half-star development witnesses outside these regimes |
| P36 | 10 Q4(1) | partial | Batch05: Separated discrete and localized character bounds; countable domination; consistent Q-set and supremum-c examples | ZFC existence or prohibition outside bounded-character/first-countable regimes |
| P37 | 10 Q4(2) | partial | Batch06: Kernel-container diagonal; pointwise high character necessity; pseudocharacter countertest; relative-normality and cardinal sum failure | Normal host with c high-character discrete points escaping small kernel containers, or impossibility |
| P38 | 10 Q5 | partial | Batch06: Exact separable-host subclass; l(X)<=c sufficient via finite cylinder supports; linked and locally compact routes; carrier-choice counterexample | Intrinsic carrier existence criterion outside proven classes |
| P39 | 10 Q5 normal case | partial | Batch06: Exact separable-normal-host subclass; canonical real observations; normal tower iff local eventual expansion; deleted plank failure | Construct a carrier with both relative-star and normal expansion or another normal host |
| P40 | 10 Q6 | partial | Batch06: Published upper bound c with binary-code recovery; conditional lower bounds at all kappa<c under Q-set hypothesis; nonnormal punctured cube and countable extent endpoint | Optimal ZFC range and attainment at c for normal discrete-kernel class |
| P41 | 10 Q6 ZFC case | partial | Batch06: Conditional Q-set normal branch Psi transfer; exact countable-exception selector; MAD obstruction; high-character gate in CH | ZFC non-Psi construction with high-character discrete points or general prohibition |
| P42 | 11 Q7 | partial | Batch07: exact sr/finite-star equivalence in pseudocompact class; ZFC strict levels 1.5,2,2.5 (literature and MAD transfer), shell criterion, quotient and retract; follow-up: closed pseudocompact-fiber maps onto paracompact bases give 2.5-sr; weakly Lindelof countably paracompact spaces give 1.5-sr; Sharp continuation: weakly Lindelof alone gives 2.5-sr, finite center incidence gives 3->2.5, deleted uncountable grid outside older regimes still 2.5; fixed-refinement finite-budget rule refuted. | Choose an alternative 3-refinement carrying locally finite indispensable 2.5 labels for every U, or construct a strict example outside metacompact/weakly Lindelof and prior closed-fiber regimes. |
| P1001 | Ch60 Q1.1 author version | partial | SeparatorRecovery exact base audit | Construct compatible separators of bounded dimension; gluing alone does not control dimension. |

Final source audit: [48991014102](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48991014102), SHA `2a6c20e3ac11fbdf1d3c6b386d16fc48048d15fb`: 9/11 jobs successful, 23 named audit declarations; TargetRecovery and IsolatedLiftRecovery remain failed. See FiftyRecoveryProofs.md for exact errors and remaining tasks. No counter change.

## Continuation batch 01

See [FiftyBatch01.md](FiftyBatch01.md). P84, P88, P89, P69, P70: five written routes each. P70 promising sufficient theorem; not yet promoted. Original cohort preserved separately in FiftyContinuationScope.json; P49 is control and P1001 additional. Exact repair audit b1415e11f582efe4d0b0eb9d482ac77165eb9add, run 48993128944, all 11 jobs successful (29 named reports), TargetRecovery job 150692039454, IsolatedLiftRecovery job 150692039383. Existing detector workflow triggered automatically on that initial repair push (48993128971); changed to manual dispatch before continuation to avoid repeating the 100 queries. No main changes.

## Continuation batch 02

See [FiftyBatch02.md](FiftyBatch02.md). P72/P73 complete written ZFC examples, exact formal audit pending; P78/P79/P80 partial. Five distinct routes per ID. Prior P70 scoped detector trace: run 48994201611, two actual supported subgoals recovered, three unsupported full targets; no 100-query replay. CompactParameterRecovery compiled at 3693d86, but its job 150695441876 failed the axiom parser because a named report was wrapped over multiple lines; the multiline matcher was corrected with unchanged allowlist and count. FanRecovery added to verify actual topology compact support and two obstructions. No main changes.

## Continuation batch 03

See [FiftyBatch03.md](FiftyBatch03.md). Five routes each on P81/P24/P25/P1/P2; P25 connected-model-fiber theorem and separable case proved, P1/P2 local-global compression exact but consistency open. P70 complete-derived sufficient criterion; P72/P73 complete written answers, substantive cores audited at 9c92922f, run 48995246123 all 13 jobs green. No main/counter change.

## Continuation batch 04

See [FiftyBatch04.md](FiftyBatch04.md). P3/P5/P6/P7/P8: five routes each, exact subclass characterizations and failure tests; no full new closure. 20 of the original 31 indexed rows now mathematically attacked, 100 routes. No main change.

## Exact continuation checkpoint

The initial failed-module report above is historical. The repaired 11-job run and final 13-job run are documented in [RESEARCH_HANDOFF.md](../RESEARCH_HANDOFF.md); 35 clean reports at exact SHA 9c92922f. See [scope](FiftyContinuationScope.json), [scoped traces](FiftyScopedTraces.md). 20/31 previously indexed rows worked (100 mathematical routes), 11 remain. No main or denominator update.

## Continuation batch 05

[FiftyBatch05.md](FiftyBatch05.md): P9/P21/P34/P33/P36 five routes each; all partial, conditional results distinguished. 25/31 of initially indexed entries attacked. Next P37. P82/P83 delegated, not reworked.

## Continuation batch 06

[FiftyBatch06.md](FiftyBatch06.md): P37/P38/P39/P40/P41, five routes each; exact normal compact-row tower expansion criterion, l(X)<=c carrier sufficient condition, and Psi countable-exception selector. All partial for full original questions. 30/31 previously indexed attacked. Next P42.

## Continuation batch 07

[FiftyBatch07.md](FiftyBatch07.md): P42, five routes; exact finite-refinement equivalence in the pseudocompact class, three ZFC strict low levels, higher levels open. All 31 formerly indexed rows now have five mathematical routes. P82/P83 reserved for the other front.

## Follow-up A

[P42 higher-level attempts](FiftyFollowupA.md): new written closed-fiber and countable-cover exclusion criteria; general levels n>=3 unresolved. Existing three levels retained. Lean audit pending.

## Continuation batch 08 — existing partials

[FiftyBatch08.md](FiftyBatch08.md): P48/P50/P51/P92/P60 advanced with new proofs; no full new numbered closure. P82/P83 delegated. Next open front P85 (sigma-HCP refinement), after exact new CI review.

## Follow-up B

[FiftyFollowupB.md](FiftyFollowupB.md): exact finite matching characterization of hereditary closure preservation in regular k-spaces, including finite common point cores. P85/P86 remain partial; no new Lean declaration. First unworked existing partial after this follow-up: P87 (extract sigma-CP k-network from k-semi-stratification). P82/P83 delegated.

## Follow-up B

[P48/P50/P51/P92](FiftyFollowupB.md): two new attempts each, all partial (conditional/exact subclass results clearly scoped). New FollowupRecovery.lean targets countable arm separation, arbitrary dense product witness recovery, and localized sequence lifts. Audit pending.

## Sharp continuation from 8554c5a

P42 [shell and incidence](P42-sharp-shells.md), P92 [finite rank and compact obstruction](P92-sharp-incidence.md), P86 [punctured labels](P86-punctured-incidence.md). All three remain partial. No changes to P82/P83 or solved entries. Exact source SHA 1a11435eb1c48174ccffda556b2dc531217f70ad; 15 new named declarations pass in runs 49007449364 and 49007449400, existing 16-job aggregate 49007449467 also green.

## P92 variable-rank continuation

[New proofs and conditional PFA compact answer](P92-variable-rank-incidence.md); [actual opt-in finite controls](P92-ReformulationTrace.json). [P86 reserve trajectory proof](P86-trajectory-codes.md). Both remain partial at the original scope. Exact new Lean audits pending; no main or counter update.

The compact-source route now also has an exact ambient weak-character criterion in section G, not just a relative point mark. Its dedicated Lean audit is pending at the time of this entry.

### Verified P92 continuation audits

All 15 named reports passed (5 variable ranks, 6 Baire incidence, 4 compact stationarity); exact source SHAs and blob hashes in [section H](P92-variable-rank-incidence.md#h-exact-audit-evidence-completed). P92 and P86 remain partial. No main/counter changes.

## P92 Vietoris continuation

[New upper-core, one-point-per-fiber and transport arguments](P92-vietoris-stationary.md). [Real scoped detector traces](P92-VietorisCatalogueTrace.txt). Compact and general variants remain partial, no main/counter changes. All 14 exact reports passed (7 Vietoris, 4 upper ranks, 3 adapted ranks); see the manuscript's completed exact audits.

## P92 closed-slice continuation

[New proofs, counterexamples, and detector evidence](P92-closed-slice-recovery.md). Compact variant remains partial. No promotion. All 12 mathematical declarations passed; 2 guided terms independently replayed. See exact completed audits in manuscript.

## Compact P92 joint rank continuation

[New no-gain theorem, binary contacts, and refutation of the tail-window rule](P92-joint-rank-residual.md). Prior residual and product audits confirmed; no original-scope closure or promotion.
