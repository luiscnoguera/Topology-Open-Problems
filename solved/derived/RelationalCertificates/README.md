# Relational certificates — composition and the P34/P35 star-covering bridge

Let R ⊆ A×B and T ⊆ B×C. Saturation Sat_R(S)={x:∃y∈S, R(x,y)} is monotone and Sat_R(Sat_T(S))=Sat_(R∘T)(S). Finite domination of a relation on A means there exists a finite F⊆A with Sat_R(F)=A. It transfers along surjective relation-preserving maps and is preserved by coordinatewise products. Failure of finite domination yields a sequence s with not R(s_j,s_i) for i<j: recursively choose a point not dominated by the finite set of preceding choices. The converse fails for arbitrary relations, even reflexive symmetric ones (an infinite set of leaves all adjacent to a central vertex).

For an open cover U of X, let R_U(x,y) mean some member of U contains both x and y. Sat_R is the usual star, and the composite relation gives the double star. For a continuous map f:Y→X with Y countably compact, the pullback relation is finitely dominated. Otherwise an obstruction sequence in Y has a tail cluster point y (derived from the countable open-cover definition using complements of closures of tails); two sufficiently late terms then lie in the preimage of one cover member containing f(y), a contradiction. When f has dense range, every x shares a cover member with an image point. Thus one additional star covers X. In particular any space with a dense countably compact subspace is 2-starcompact. No separation axiom is needed for this implication. A counterexample to P34 or P35 cannot contain a dense countably compact subspace.

If a cover has no finite double-star certificate, the obstruction sequence has pairwise disjoint nonempty open first stars. This is weaker than local finiteness: pseudocompactness alone does not rule out infinitely many pairwise disjoint open sets, and CCC only rules out uncountably many. This distinction remains the central obstacle for applying the implication in full to pseudocompact spaces or groups.

Source questions: Bennett–Lutzer and Bonanzinga–Matveev chapters in [Open Problems in Topology II, publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf); chapter 2 Q2 and Q3, printed marginal numbers P34 and P35. These ask about CCC pseudocompact spaces and pseudocompact topological groups, respectively, which fail 2-starcompactness. The general questions remain unresolved in this project.

[Lean source](RelationalCertificates.lean) · [CI 48421914555](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48421914555) at 35af56e8da045c3165e4c0f8da80ed6f82a20560. Seven printed audits: sat_comp, dom_transfer, dom_product, infinite_obstruction, countCompact_tailCluster, dense_countCompact_two_star, star_packing. Only propext, Classical.choice, Quot.sound; no sorryAx.


## Minimal rectangles and P22

The five theorems in `MinimalRectangles` abstract Gruenhage's minimal-rectangle argument in Bennett et al., *Lines, Trees, and Branch Spaces*, Proposition 4.3 (https://www.math.wm.edu/~lutzer/drafts/TreesLinesBranchSpaces.pdf). Countable lower cones and countable antichains make compatibility neighborhoods of minimal pairs countable; well-founded minimization gives star-countable rectangle refinements for tree-like bases. Lean CI [48446470147](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48446470147) succeeded, exact source blob `e9ea9684bd0489ac01621f647024b2f9545e87f3`. All five audits contain only standard Lean axioms. This is a reconstruction of a published argument, not a new unconditional Souslin-tree construction. See ../../P22/README.md for the original problem and scope.


## Feeble compactness and countable clopen components (verified)

CI [48448053441](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48448053441) succeeded at 6a17ae246076135247fb6fde40679b4535f0f77d, source blob a7ccff75b00307602519a35255c0ce29a8267ddf. Five FeebleTransfer audits prove equivalence of countable open-cover finite dense subunion and open-tail clustering, and finite double-star domination from countably many first-star centers, including dense sequences. For Tychonoff spaces feeble compactness agrees with pseudocompactness by the classical theorem; this identification is not formalized here. The general P34/P35 remain open in this research. Six StarComponents audits prove countability of graph components with countable neighborhoods, transitivity, symmetry, equality of intersecting blocks, closedness of blocks of open covers, and countable component covers. Component blocks are also open (block_open). Thus star-countable refinements partition into clopen pieces covered by countably many refining sets. Full paracompact upgrade and Souslin branch model still not formalized. All audits standard axioms or fewer, no sorryAx. Earlier failed runs superseded.

## Exact constraint compression and local finite refinement (verified)

CI [48449352359](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48449352359), commit 4967e3e63655ebbf2f32a19fa619f1a3c7d96927, archived blob d8fa47f0748b4c960a3112e44e25139e21a75cba. Eight new audited statements, standard axioms only. The abstract finite-realizability predicate is equivalent to existence of a finite obstruction for every inconsistent family; for all closed constraints this principle characterizes compactness. It applies in each compact fiber. Decreasing families with nonempty finite traces are finitely realizable, not necessarily globally realizable without compactness. For P22, block_codes gives a natural-number code injective on each clopen intersection component; locally_finite_of_shrunk_star_countable constructs an open locally finite refinement by deleting finitely many earlier closed traces in each block. These are classical compactness/refinement mechanisms, not additional foundational axioms. The published Souslin branch construction is still imported as literature.

## Cone pruning and exact compact-fiber calculus

CI [48450199318](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48450199318), source blob `719cc8d33154bd58194a8c1667d781398b1886d1`, archive commit `2a94699b769953b31247f3ce26b02adec90935b6`: six audited theorems depend only on propext, Classical.choice, Quot.sound. ConePruning.rich_every_rank, rich_antichains_countable and full_height_ccc_pruning establish the structural core of [P31](../../P31/README.md). ConstraintCompression.compact_fibers_image_intersection and compact_fibers_iff_image_intersection characterize compact fibers exactly: existential image of a total intersection of closed sets equals the intersection of images of their finite intersections. No topology on the codomain required. compact_preimage_by_constraints proves compact preimages of compact subsets for closed maps with compact fibers by two-stage finite consistency. Classical compactness results, not novel axioms.

## Chain compression, category traces and star depth

[CI 48452236510](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48452236510) succeeded on exact blob `3b36fc521e4fc4182f0be7ab6e7b075fb4af27f2` (main archive commit `fe286e33362b88d279333e741f896aedbb22c994`). Twelve new audited statements, standard axioms only.

- ChainCompression: `chain_large_fibers_countable`, `ccc_sigmaChains_countable`, `sigmaChains_suborder`, `no_uncountable_ccc_suborder`, `gamma_lindelof`. In a CCC LOTS, uncountable vertical sections of one product-order chain yield pairwise disjoint nonempty intervals. A countable chain cover of the square forces the LOTS countable. Pullbacks to suborders preserve chain covers. Together with published gamma Countryman existence, this solves P30; see [P30](../../P30/README.md).
- CategoryWitness: `weakPerfect_embedding`, `trace_meeting_of_gdelta`, `weakPerfect_openEmbedding`, `weakPerfect_closedEmbedding`. A weakly perfect space passes the property to open and closed subspaces, and to embeddings with the required dense-G-delta trace condition. The arbitrary hereditary question P26 is not solved; density alone does not ensure the chosen witness meets the trace.
- RelationalCertificates: `feeble_three_star`, `feeble_two_star_obstruction`, `feeble_two_star_of_finite_crossings`. Feeble compactness gives finite triple-star domination; failure at depth two forces a disjoint sequence of first stars with one cover member meeting infinitely many. Finite-crossings condition therefore suffices at depth two. General P34/P35 remain unresolved.

## Hereditary and monotone covering compression

[CI 48453591040](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453591040) and [CI 48453759493](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453759493) succeeded; eleven new audited statements in exact archived blob `9d106f9ce69ce59859ea6b51bd0a61b475bc5c8f`. HereditaryCompression establishes closed Lindelöf traces, countable unions of such traces, perfection plus Lindelöfness implying hereditary Lindelöfness, the converse for regular spaces, CCC from hereditary Lindelöfness, and trace lifting. For GO spaces the countable pseudocharacter at a point implies a countable local base using convexity and at most two fixed one-sided ray tests. MonotoneCompression proves mL implies Lindelöf and reconstructs Gruenhage's Theorem 2.1 for arbitrary indexed neighborhood-pair constraints. See [P10–P14 common proof](MonotoneCovering.md) for exact literature inputs and scope.

Final CI 48454413055 verified four more audits, exact blob `aa7f5bdc1fc59b753146c26b36476178aa7f81a1`: perfection is hereditary under embeddings; weak perfection forces G-delta singletons and countable local bases in GO-spaces; integrated P14 reduction with imported Gruenhage theorem. Fifteen new audited statements in total this iteration. General P26 remains open here.

## Point-countable bases and disjoint category gluing

[CI 48455734348](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48455734348): `PointCountableCompression.glue`, `pair_intersections_pc`, `convex_pair_base`. Local point-countable bases subordinate to a point-countable open cover glue globally; pairwise intersections preserve point-countability. A point-countable open convex directed-separating cover of a LOTS with interval neighborhood tests yields a point-countable base. P21 reduced to constructing the separating family; no general resolution claimed.

[CI 48456346834](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48456346834), exact blob `09648282e9d1669355c3f153c68755ceeea5a1c3` archived at `a13eabd08a03809efa3d915b45c87aaa25cce43f`: four new audits `CategoryWitness.disjoint_gdelta_glue`, `monotone_disjoint_carriers`, `discrete_gdelta_of_carriers`, `weakPerfect_of_discrete_traces`. Arbitrarily indexed G-delta families with disjoint open carriers glue to a G-delta by synchronizing the countable tests. A monotone-normal point-neighborhood operator gives disjoint carriers to relatively discrete sets; singleton G-delta and dense relatively discrete witnesses in every closed trace suffice for weak perfection. P26 general hereditary question remains unresolved.

## Point-finite and compact-carrier category compression

[CI 48458698678](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48458698678) SUCCESS, exact blob `6c42c9fdbbef0e3bd306ace1e532ead27b84dda9`, main `0ffdf783d544c8a1d39f46e3efc1068d1ba46e3c`. Five clean audits: `pointFinite_gdelta_glue`, `decreasing_tests`, `pointFinite_gdelta_glue_general`, `meager_piBase_dense_gdelta`, `compactCarrier_gdelta_glue`. The compact-carrier theorem uses the existing `ConstraintCompression.decreasing_finiteRealizable` and `compact_compressed` in the index space. For each x, active carrier indices form a compact set and each closed decreasing test must admit a common index; this allows countably many open tests to be synchronized across arbitrarily many carriers. Finite multiplicity is a special case with discrete index space. Countable multiplicity alone fails (Q as union of singletons carried by R). The meager pi-base diagonal argument recovers the mechanism of Bennett–Hosobuchi–Lutzer, *Weakly Perfect Generalized Ordered Spaces*, Props 3.7–3.8, https://www.math.wm.edu/~lutzer/papers/wkperfhouston.pdf. Prior Lemmas 2.1, 2.2 also correspond to archived first-countability and discrete-trace theorems. General P26 remains unresolved; relative G-delta need not be ambient G-delta.

### Countably compact active carriers: weaker exact law

[CI 48459265519](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48459265519) SUCCESS; exact blob `16deba505f895656f8a73fcbb49189610f8992b8`, archive `28adec0ae9b6ea713fb424b63cfe146591a61c70`. Four new audits prove compact -> countably compact cover property, equivalence of the countable open-cover property and finite-to-global realization for countably many closed constraints, nested realization, and countably compact active-index G-delta gluing. Full compactness is unnecessary when constraints are only countably many. P26 original hereditary question remains unresolved; this does not turn relative G-delta into ambient G-delta without additional hypotheses.

## Exact finite-fiber arbitrary-test calculus and weak perfection transfer

[CI 48460465048](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48460465048) SUCCESS; exact archived blob aafbbae3bcbd325453b110b4813541874ec0789f, main 5ec368b21d29f522e95a0649d041f8ebb327f2e9. Six audited statements: finite_fiber_realize, finite_fibers_image_intersection, finite_fibers_iff_all_tests, gdelta_image_finite_open, gdelta_sequence, weakPerfect_finite_open_image. Finite fibers are exactly the ones realizing arbitrary finitely compatible constraints (no closedness assumption), equivalently the image of total intersection equals intersection of finite-test images for every family indexed by the domain; finiteness implies the law for any index type. Finite-to-one open maps take G-delta sets to G-delta sets, and continuous open finite-to-one surjections preserve weak perfection. No closed-map premise. General P26 hereditary question remains unresolved.

## Full P26: ordered dense-trace repair (supersedes prior partial status)

[CI 48463471888](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888) SUCCESS on branch commit `8b64126374fd7b761df3ce2ac666192bb36d54aa`, source blob `4463990ac0ac69a381c26104fe30af18b8630e87`, archived main `d953029126f43add23666039fc442bf08a55ae4e`. Eight audited declarations: `OrderedCategory.maximal_disjoint`, `disjoint_selection_subsets`, `convex_test_sample`, `repair_dense_tests`, `weakPerfect_ordered_embedding`, `convexLocal_subtype`, `convexLocal_of_basis`, `P26_hereditary`. All exactly standard axioms, no sorryAx. Given decreasing relatively dense open tests with intersection in a closed C, maximal disjoint convex carriers at each level select samples D_n; all subsets of each D_n are ambient G-delta. For B=union D_n, R=intersection_n [V_n union (B minus V_n)]=E union B is G-delta because each exceptional trace sees finitely many levels. Convex bracketing ensures density. Pull back tests from the ambient weak-perfection witness and repair the possibly nondense intersection. The full arbitrary-subspace theorem is verified, without additional trace density, Baire, separability or monotone normality premises. See [complete proof](../../P26/README.md); independent review remain pending.

## P29: countable boundary repair

[CI 48466298369](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48466298369) SUCCESS, exact blob `cfcd469372731c6248d93fa44f287a9a99296ae1`, archive `3defb50490285e4e82cc1abdb3f651c7eb854fbf`. Nine standard-axiom audits: `between_disjoint`, `twoSided_exceptions_countable`, `chainTests_realize`, `carrierModel_countable_repair`, `cutCell_countable`, `small_cell_partition`, `local_children`, `refine_partition`, `countable_repair_scheme`. Convex maximal-chain certificates force a G-delta after countably many endpoint exceptions are removed. Conversely a G-delta plus countably many exceptional points admits a nested countable convex partition scheme with unique branch realization by compactness. [Complete written proof and tree/lexicographic bridge](../../P29/README.md); not yet one fully formalized original statement.

## P28: exact convex quotient criterion

[CI 48477458303](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48477458303) SUCCESS, job 148916435056, source commit 8a8e3d8b487a51e710668520ca43389119f7d1d5, blob 6a78207c6df3c124f3ef0ef10a90f63a8a10d1bf, main e54668a090af3f4b42c9ae4ffaa472c21ac93fae. Six standard-axiom audits. For any monotone surjection q:A→J from nonempty real order A, the two-level tree has the required branch order and avoids copies of A among siblings iff neither J nor a fiber contains an ordered copy of A. The uncountable P29 case supplies a separate sufficient condition with no quotient assumption. P28 general classification remains open here. Main aggregate 48477933514 SUCCESS.

## Grafting and diagonal-cut compression

[CI 48480162033](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48480162033) SUCCESS, job 148925482191, branch commit 284d0bc59af2054a0a003ccdf74c772afc658c0c, blob d04e4c5dbc784e2da3b17124c4f94cd656c5d0a1, main archive ca72e3e560d4f702c812079a619fe9131d8708e3. All fourteen new audits standard axioms only; 172 printed axiom audits across the file.

Seven BranchCategory.Graft audits: orderedTree, join_maximal, maximal_join, joinEquiv, no_copy, representation, P28_graft. A monotone quotient can be represented by grafting arbitrary local well-founded ordered trees under roots. Maximal branches and strict lex order are preserved; avoiding A in J and in each local sibling set suffices, without requiring each fiber to avoid A as an order. P28 general still open.

Seven DiagonalRepair audits: countable_separation, separated_intervals_countable, countable_cut_probes, countable_ray_certificates, uncountable_ray_crossing, ray_crossing_smallDiag, P27_order_topology. Small diagonal and Lindelöf pass from a GO-space to its order topology. [P27 affirmative written proof with external metrization bridge](../../P27/README.md). No full Lean metrization theorem claimed.

### Final Gδ image bridge (verified)

[CI 48485761909](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485761909) SUCCESS, job 148944113023, branch commit `951dfeb62b049f2f24074b3cf83f58ba3c571f66`, blob `62138c4e1c8dbcf042e4e5bc880c4a97f85b6e9c`, archived verbatim in main `8a1cdad830146084dc9f77a014936d6fbc86fbc2`. Four additional audited declarations: `fiber_closed`, `fiber_gdelta`, `trace_of_gdelta_image`, `twoStar_of_gdelta_image`. All thirteen CoordinateCompression audits use only standard Lean axioms. This formally connects compact Gδ-preserving product maps and Gδ-dense subsets to the product theorem and continuous image transfer. The classical group completion and compact-group representation theorems remain explicit external inputs; no full internal group theorem.


## Exact Gδ trace lifting and P34 (partial)

[CI 48490262673](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490262673) SUCCESS, job 148959150731, branch commit 2fcfc37fcbc9517fa5919c356c897ea7103d14eb, blob 50992b741e150765ab13e57d7caace844b08f47c, archived main 43187c768b57a24728305ec7354422d624ee1801. Four standard-axiom audits: gdeltaDense_of_feeble, fullTrace_iff_fiberInterior, twoStar_of_fiberInterior, P34_fiber_compactification.

A dense feebly compact subspace G of a regular ambient Z meets every nonempty Gδ of Z. Proof: around a point of the Gδ take open shrinks of each countably many defining opens; finite intersections meet G, and an open-tail cluster point in G belongs to all the corresponding closed shrinks. This uses the existing openTailCluster_of_feeble.

For an arbitrary map f from a product, all Gδ-dense G⊆Z have full countable coordinate traces in f^-1(G) iff the image of each nonempty countable-coordinate fiber contains a nonempty Gδ subset of Z. Necessity uses the complement of a fiber image lacking such a subset; sufficiency is direct intersection. Unlike the old sufficient Gδ-image premise, this exact condition (FiberInterior) need not make the full image Gδ. No continuity or compactness is needed for the equivalence itself.

For continuous surjective f from a compact product with countable factor bases, if FiberInterior f holds and G⊆Z is dense feebly compact in regular Z, then G is 2-starcompact. No CCC assumption is required for this exclusion theorem. It applies to the product-type compactifications used for P35 and narrows the possible P34 counterexamples, but it does not establish that every CCC pseudocompact space has such a compactification. P34 general remains unresolved.

## P34 quotient counterexamples

[Constructions, proofs, and limits](../../../research/P34-gated-and-skeletal-quotients.md). [Lean run 48494684509](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48494684509) passed on branch commit 39cb47dc7a994a50ce594a7c63c74bad273957d1. Eight individual axiom prints in GatedCube and BlockGates use only standard axioms. Exact source blob 4499c08c96cdfe3213d42ac8dc08a5fba31f63a7 archived in 6905378. The Lean results cover continuity, surjectivity, full traces for coSigma, failure of full traces for its pullback, and finite traces versus missing countable trace for the block pullback. The pseudocompactness arguments, skeletal exclusion and characterization via compact presentations are written proofs. The numbered P34 question remains unresolved here.

## Compact presentation lifting and skeletal exclusion

[CI 48582027496](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48582027496) SUCCESS, job 149278081448, source commit ebb559d699f09aabb1a71079763025826ffecbcb, blob 9702ac6cab8f1b7f59c858689cc1a7039e636ec7, archived byte-identically in main 4322273b2bdec6540de4e4c961a721f480ada93b. Twelve CompactLifting audits use only propext, Classical.choice and Quot.sound. No errors or warnings.

Theorems: feeble_interior_sequence, gdelta_shrink, image_inter_sequence, dense_preimage_of_closedSequenceMeet, skeletal_gdelta_lift, P34_skeletal_compactification, tower_closed, tower_dense, towerZero_nonempty, universal_split_iff_closedSequenceMeet, closedSequenceMeet_iff_countablyCompact, countablyCompact_iff_split_lifting. CountablyCompactTrace is the ordinary countable-open-cover definition because the pinned Mathlib lacks the recent IsCountablyCompact API; its equivalence to the decreasing closed-set property is proved. For a dense countably compact G in compact Hausdorff L, universal split compact Hausdorff presentations with dense pullback meet every nonempty closed Gδ; conversely the switch tower proves countable compactness. The forward lift actually meets every nonempty Gδ and does not require splitting. Skeletal maps from compact regular spaces lift dense feebly compact targets to Gδ-dense preimages. Product presentations give TwoStar under the explicitly stated factor-base and point-Gδ hypotheses, both satisfied by compact metrizable factors. P34 general unresolved. [Written proof](../../../research/P34-gated-and-skeletal-quotients.md).


## P28 extremal branch obstruction — verified partial result

[CI 48590580198](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48590580198), job 149309032833, branch commit 69d2571c82551fcf531a6876bdb462ad631e9e16, exact blob eb6e840f6332ac1efc5c5027450e6f5f27bc0e11. Four individual audits (min_below, good_chain, rightmost_branch, branch_rep_has_max) use only propext, Classical.choice, Quot.sound. If every sibling class of an ordered well-founded tree has a rightmost member, its maximal-branch order has a greatest element. The omega-type no-copy obstruction is a further candidate, not part of this verified snapshot. See [research note](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/P28-extremal-branches.md). General P28.


## P28: order type omega excluded — verified

CI [48592686724](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48592686724), job 149316663374, commit 7a2ecc42e6e6eeadd5901dbb9bdeab5f732bb6b4, exact blob e4c38ea4ce0011db223e2cbc7206ae9ae6dcf2a1. All six Extremal audits standard axioms; two new theorems omega_forces_rightmost and P28_omega_obstruction. The previous 48591885661 and 48590846192 failures superseded. Publisher preview printed p.6 Q19 rechecked: it requests classification of real subsets under no-copy node orders, not a universal yes/no, so omega is a verified excluded order type, not a full resolution. Funk–Lutzer 2005 Proposition 4.8 already excludes Q; their Proposition 4.10 uses related extremal branch selection. The order-dual omega-star and broader classification are next.


## P28 duality — verified

CI [48594525071](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48594525071), job 149323310372, commit f76e97234c2da905be7adcb487b2321c2b37a770, exact blob 720a21ca396c6fb949aeecc0832210b7a39a7313. Reverse sibling comparisons and reverse A through an order anti-isomorphism. P28_omegaStar_obstruction verified, no sorryAx. Partial classification only. Scope and prior art remain as before.


## P62–P63 — universal consonance detector classification verified (literature-assisted)

[CI 48608685669](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48608685669), job 149374701196, exact source commit c7d1cbe2246821c646c660085c209f58735f596d, blob 572f445a0ee92489cb33617518748c884333c37b, archived in main 076b7f1b7a3eeae31e74fd88fe33a3957bb6e678. Ten new standard-axiom audits, full file green. Topology equality iff finite certificate compression; open embedding preserves consonance in restriction direction; generic point makes all tests trivial or singleton for targets with symmetric specialization. Integrated universal_detector_characterization iff SierpinskiPair for every domain in witness universe, assuming hx : ¬ Consonant X (external known Q witness from printed book p.19; not internally formalized). Printed Q8 p.18 imposes no separation restrictions; p.17 explicitly defines compactness without separation; written pair/subspace and partition topology crosswalk. P62 general iff and P63 exact Alexandroff case mathematically closed; not claim self-contained Lean proof of Q dissonance. [Proof](../../P62-P63/README.md). P76 partial only; R case for completely regular domains is published (Dolecki–Mynard Prop.2.4).


## P28 successor well-orders — verified partial result

[CI 48609638459](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48609638459), job 149378119085, [commit 750d271](https://github.com/luiscnoguera/Topology-Open-Problems/commit/750d27165a73b82f8d33bcab4c657d96a41c6856), exact blob a35be33e753de3d4cf34966f0915c62491bec693. Both monotone_self_ge and P28_wellorder_max standard axioms. Well-founded induction proves any strict self-embedding g has x≤g(x); with maximum m, g(m)=m. Splitting off m gives a two-point convex quotient, neither it nor either fiber contains A if A has ≥3 points. Apply verified P28_convex_quotient. This is a partial classification, not arbitrary scattered orders. Proper inclusion alone does not prove rank descent (e.g. even natural numbers contain an order copy of N). Prior parser failure 48608938815 superseded.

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

- [P28 finite mixed sums](P28FiniteMixedSums.md): complete family classification, including grafts of one-sided blocks.
- [P76 scalar masks](P76ScalarMasks.md): completely regular domains and distinguishable-path targets.
- [P374 clopen quotient](P374ClopenQuotient.md): reconstruction of the published equivalent witness, not the forcing solution.


- [P28 scattered real orders](P28Scattered.md): complete scattered family, using Hausdorff decomposition and inductive certificate theorem.


- [P28 complete countable classification](P28CountableClassification.md): countable nonscattered obstruction by branch avoidance, exact forbidden-copy equivalence with Q, and positive scattered family using classical Hausdorff decomposition. Not full P28.


- [P28 embedding-rigid Bernstein orders](P28RigidBernstein.md): positive uncountable family outside P29; verified quotient and no-countable-tree theorems, written ZFC existence, published countable-node reduction.


- [Target retracts preserve concordance](../../P65-P67/README.md): postcomposition is continuous for both Isbell and greatest splitting, with exact pullback for retracts. The counterexample transfers to all targets having a nonconcordant retract.

- [P68: totally disconnected targets excluded](P68-totally-disconnected.md): constant-function obstruction, partial result.

- [P77: metric concordance](P77MetricConcordance.md): complete metric-domain equivalence for real targets and targets retracting onto R, conditional on the published Jordan implication.
- [P68: generic-point transfer](P68GenericPoint.md): all T1 targets excluded as universal detectors on unrestricted domains; published nonconcordance witness explicit. General P68 unresolved.

- [Chapter 49 Q5.3 — exact robust persistence certificates](Ch49RobustPersistence.md): finite-order envelope realization and binary dual uniqueness verified; closed-surface minimum-cost formula proved in writing and exhaustively tested on small meshes. Partial model of Q5.3, not complete reconstruction.

- [Chapter 49 Q5.3 — two independent persistent cycles](Ch49JointPersistence.md): exact instance-specific minimum inspection cost by joint support and three nonzero combinations, at most six late filling obligations, arbitrary simplex readings. Partial model of Q5.3.

- [Chapter 49 Q5.3 — arbitrary fixed persistent cycles](Ch49RankPersistence.md): full augmented signature rank, optimal cost-ordered independent-row scan with guaranteed birth, homogeneous late simplex cofaces, and exact abstract H1 module criterion under guaranteed skeleton. Partial model, not full reconstruction.

- [Chapter 49 Q5.3 — full abstract H1 persistence module](Ch49ModulePersistence.md): exact penultimate-arrival criterion and minimum face-read cost with guaranteed skeleton, arbitrary simplex offers reduce to faces. All-degree extension and ambient obstruction in writing. Partial model of Q5.3.

- [Chapter 49 Q5.3 — robust geometric prism certificate](Ch49PrismGeometry.md): tubular zero graphs with ambient isotopy, exact independent-box nodal test and linear-time minimum-cost path algorithm; conditional C^k tolerance estimates. Partial reconstruction family.

- [Chapter 49 Q5.3 — ambient field homotopy without a known tube](Ch49AmbientHomotopy.md): convex smooth families with box sign/derivative margins and boundary exclusion, exact fixed-test Bernstein coefficient inspection cost, mixed observables complete for uniform regularity, and conditional Whitney flow bounds. Partial reconstruction family.

- [Chapter 49 Q5.3 — exact unique crossing without monotonicity](Ch49UniqueCrossing.md): edge and adjacent-layer reduction, optimal weighted coverage; partial family.

- [Chapter 49 Q5.3 — compatible prototypes and certified persistence](Ch49CompatiblePrototypes.md): robust reformulation, correlated measurement LP, simultaneous transport and finite ambient semialgebraic catalogue; partial constructive coverage.

- [Chapter 49 Q5.3 — complementary coverage and smooth cloud renderer](Ch49Coverage.md): common C^0 offset renderer for reach-bounded connected hypersurfaces; theoretical finite-k smoothing and quantitative Whitney transfer with signed-distance bounds; independent correlated LP oracle. Conditional constructive coverage.

- [Q5.3 Common cloud components](Ch49CloudComponents.md)
- [Q5.3 Reach pair transport](Ch49ReachPairTransport.md)
- [Q5.3 Singular ideal transport](Ch49IdealTransport.md)

## Moving sections and adapted cuts

* [BoundedSwitching](P1144BoundedSwitching.lean) transfers endpoint limit relations across finite unions and bounded concatenations, then excludes compact families of bad endpoint pairs. [TransverseClocks](P1144TransverseClocks.lean) checks clock control, single crossings and the variation obstruction for opposite translations. [Full written argument and assumptions](../../../research/P1144-moving-sections.md).
* [AdaptedCut and PlaqueTransport](Ch49AdaptedCut.lean) prove continuous selection of moving roots, quantitative bounds and continuous inversion for a parameterized contraction, including fixed-data control. [Application to base and radius correction](../../../research/Ch49-SIPKP-plaque-transport.md) uses external controlled foliations and written ambient extension within each source box.
