# A common framework: certificates, obstruction ranks, and preservation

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


2026-12-09. This is a map of verified proof mechanisms, not a universal solution to the book. The source modules and successful CI runs are in [solved/derived](../solved/derived/README.md).

## Four checked operators

1. Simulation: a relation matching every source obstruction edge to a target obstruction edge transfers accessibility and bounds the source rank by the target rank (P1004.acc_rank_simulation). A state-dependent ordinal budget that decreases on every edge supplies the rank directly (acc_rank_budget). No prior well-foundedness of the source is required.
2. Block composition: good finite scale sets P,Q and a geometric composition rule produce a certificate for a target predicate T. The potential (beta+1)*rho_P+rho_Q handles the reset. For the generic theorem only new-maximum target edges are required; a further scale-domination simulation is needed to cover all insertions. P1004 and the uniform fibering theorem are checked instances.
3. Sequential composition: disjoint scale sets cover the two pieces of a union. The phase switch gives beta+1+alpha, or the opposite order. This is an upper bound rather than a proof of optimality.
4. Saturation: absorb an r-separated family of mesh at most D into a (2r+D)-separated family. This shares scales at the cost of a controlled inflation. The dimension-zero union theorem is verified; it transports a cover at inflated scales of B into an admissible cover of A union B. The threshold is chosen without looking at subsequent challenger scales, so the simulation respects edges.

## Where the abstraction fails

Finite patterns alone cannot detect a copy of beta N: every finite clopen pattern on an injective sequence is realized in compact Hausdorff spaces with clopen basis. A proper trace algebra can become full on an infinite restriction. The verified Efimov reduction uses ultrafilter extensions and infinite traces, not the finite obstruction rank directly. A successful transfer must preserve incompleteness under restrictions and ensure splitting simultaneously; no construction is known in this work.

D-spaces have a related certificate extension problem: compact residuals admit finite legal batches, and sigma-compactness gives a successful schedule. Lindelofness alone does not give finite batches. No proof of the general problem is asserted.

## Prioritized next steps

- Finite-sum question (Satkiewicz §3.5, https://arxiv.org/abs/1310.1258): sharpen sequential composition using saturation at a shared last/first scale. Bound min(beta+alpha,alpha+beta) is now verified (CI 48372783094); not claimed optimal. When one bound is finite and the other infinite, the earlier bound already yields the maximum by ordinal absorption.
- Seek a multi-scale sharing rule or a genuine metric counterexample to the maximum bound; finite abstract predicates need not be realized by metric spaces.
- Extract coarse equivalence invariance and quantitative finite product iterations from the checked fibering machinery; compare existing theorems before assigning problem numbers.
- Extend the D-space covering schedule only with an explicit verified selection hypothesis.
- For Efimov, require infinite restriction stability, not finite pattern enumeration.

## Acceptance rule

Separate book-wide problem resolutions, proven derived theorems, conditional results and failed extractions. A green Lean check validates the exact statement and its dependencies. Crosswalk with original definitions and literature; or peer review without evidence. Study further book chapters in the publisher's index before labeling a question open.

## New literature bridge

[Lviv Nagata question](lviv-nagata-crosswalk.md): the Higes–Mitra construction uses laminar absorption and finite colors, giving a route from covering certificates to a coarse metric. The preprint numbering differs from the solution paper; do not silently identify printed book numbers. The core Lean extraction passed CI 48373247730 and is archived under solved/derived. Full hierarchy construction and properness remain formal proof obligations.

## Exact sequence/rank bridge (P1003)

The formal equivalence asymptoticC_iff_accessible and P1003_product passed CI 48375985110. [Reconstruction](../solved/P1003/README.md) uses the published property C theorem as a calibration case and derives it from the checked P1004 block scheduler, validating the common framework.

## New numbered targets

[Inventory](lviv-numbered-inventory.md): P1001, P1005–P1012. Nagata numerical metric and coarse controls now verified (CI 48376531271). P1009 has a published negative solution; retraction transfers may help P1010. P1007 has a remetrization characterization in Sawicki, arXiv:1309.2775, exact scope to review.

## Full proper Nagata reconstruction

P1006 (chapter version) is reconstructed and verified, including the maximal separated net and explicit proper target metric. [Proof](../solved/P1006/README.md), CI 48378936663. The previous pending notes are historical; printed numbering discrepancy remains.

## Cone completion and controlled coarse reindexing

The checked [P1010 transfer](../solved/derived/LipExtension/README.md) extends positive-cone certificates by group completion; the bound depends on diameter/separation. New [P1007 and coarse-rank extraction](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/linear-nagata-and-coarse-rank.md) uses strengthened laminar separation and scale reindexing. Pending CI is not counted as proof.

Coarse reindexing is now checked: [rank transfer archive](../solved/derived/CoarseRank/README.md), CI 48380575181. It transports every ordinal upper bound via a strictly increasing scale control.

The strengthened laminar hierarchy now yields [P1007's coarse integer-metric characterization](../solved/P1007/README.md), CI 48380853882. Same-color separation above the accumulated mesh gives diameter <=k and separation >=k in the level metric. Prior Sawicki remetrization is acknowledged; original topology is not preserved in general.

## Ordered cuts and compact networks

[P18](../solved/P18/README.md) uses a countable family of compact separating rectangles but retains uncountably many isolated points. [P19](../solved/P19/README.md) uses cut witnesses and countable selection. [P20](../solved/derived/RectangularNetwork/README.md) makes compactness a finite certificate extraction rule: local exclusion constraints can be compressed to finite intersections. Convex hull then reconstructs an open basis. CI 48421205304 verifies this transfer. Density off the diagonal is not a covering of the entire off-diagonal; the distinction matters.

## Relation calculus: common algebra of saturation and witnesses

[Verified relational module](../solved/derived/RelationalCertificates/README.md), CI 48421914555: Sat_R∘Sat_T = Sat_(R∘T); finite domination transfers under surjective simulations and products; its failure gives an infinite sequence of obstruction witnesses. For a cover incidence relation this recovers star iteration exactly, and yields the P34/P35 exclusion of dense countably compact subspaces. This is a common algebra of certificate mechanisms, not a claim that every topological invariant is finite domination. The compact approximation operator of P1012 uses a different quantifier pattern (a compact witness followed by universal neighborhoods), so it must not be identified with a single existential saturation.

## Lossless observation representation

The [observation topology module](../solved/derived/ObservationTopology/README.md) verifies an exact reconstruction, not merely an analogy. Given tests T⊆P(X), use C_T(A)={x:∀U∈T, x∈U→U∩A≠∅}. Extensivity, monotonicity and idempotence are automatic; coverage is equivalent to C_T(empty)=empty and local intersection refinement is equivalent to C_T(A∪B)=C_T(A)∪C_T(B). The realized topology has exactly this closure, and all open tests of an existing topology reconstruct the original topology. This classical representation is a formal baseline for testing our abstractions. CI 48422614319. It complements the existential relation calculus, not a reduction of all topology to a single reachability graph.

The working program has three distinct layers: exact representation (tests), transport/composition (relations and witness choices), and quantitative or ordinal obstruction analysis. A transfer is a theorem only when it preserves the relevant constraints. This distinction is essential for P1008 (continuity lost by word costs), P1012 (compact approximation not idempotent), Efimov (finite traces do not control infinite traces), and P34/P35 (disjoint stars need not be locally finite).

The extended observation module verifies continuity as local test lifting, compactness as finite local test compression, and a sharp limitation: on a T1 space a single existential relation can represent closure for all sets only if the topology is discrete. The full nine-theorem audit succeeded at CI 48422870600. This rules out a collapse of the observation layer into the saturation layer, so future abstractions must retain the necessary quantifier alternation.

## Fiber observations (verified)

Universal observation E_p(U) selects base points whose entire fiber is in U; existential observation M_p(U)=p(U) selects fibers that meet U. [Residual cover and dense-lift transfer](../solved/derived/FiberObservation/README.md) passed CI 48439793661; [D-kernel transfer](../solved/derived/FiberKernel/README.md) passed CI 48439952835. The two combine local lifting and compact/countable certificate compression. P32's separable case is checked (48440205279); the full question has an affirmative literature solution (van Wouwe + Gruenhage–Zenor), not yet fully formalized. [Handoff](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/RESEARCH_HANDOFF.md).

## Exact observation calculus and orbit quotient (verified)

[Six laws](../solved/derived/FiberObservation/README.md), CI 48442043155: universal observations preserve intersections and compose; closed maps are exactly those preserving openness under universal observations; quasi-open maps are exactly those lifting all dense sets densely, and compose. [Source orbits](../solved/derived/SourceOrbits/README.md), CI 48441493142: fixed-source target quotient is relatively open, and lower-dense countable idempotent witnesses yield a separability transfer with separable target orbits and groups. Do not conflate this with openness of the global projection. New experiments test lower-witness obstructions and translation-image compression. See [handoff](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/RESEARCH_HANDOFF.md).

## Perfect-map transfer of compact tests (verified)

[CompactApprox](../solved/derived/CompactApprox/README.md), CI 48444050145 and 48444563689: WAC is invariant under perfect surjections from regular Hausdorff domains to Hausdorff bases; AC is invariant for finite fibers. Closedness of the map and compactness of each fiber compress finite covers into an open universal observation, then compactness of the base gives finite total covers. Openness is exactly the reverse inclusion for closure/preimage and yields pointwise saturated Step transport for perfect maps. General AC lifting is not inferred; explicit sequential fan times compact convergent sequence is under formal audit. The [Lawson model](../solved/derived/SourceOrbits/README.md), CI 48444425452, discharges lower witnesses and orbit separability via compact meet minima and countable basis traces, not via assumed global openness.

The [fan product counterexample](../solved/derived/CompactApprox/README.md#sharp-failure-of-ac-lifting-even-for-open-perfect-maps-verified) now passed CI 48445105802. Even an open perfect surjection cannot lift AC in general; saturated Step commutation is strictly weaker than transport of arbitrary witnesses. Compact witnesses in the fan have finite branch support, providing a new obstruction/compression pair parallel to finite traces and rank obstructions. WAC and finite-fiber AC invariance remain exact positive results.

## Minimal certificates in two-coordinate orders

P22's published conditional construction uses a different compression principle: countable lower cones + countable antichains + well-founded minimality force countable compatibility neighborhoods of minimal pairs. Verified in `MinimalRectangles`, CI 48446470147; [P22 crosswalk](../solved/P22/README.md). This extends the relational approach beyond finite domination; not a claim that the existence of Souslin trees follows from ZFC. The concrete idempotent-model crosswalk of P1011 also passed CI 48445401606.

## Countable component compression and feeble compactness

CI 48448053441 verified five feeble-cover transfer theorems and six graph-component theorems. Feeble compactness compresses countable open covers to finite dense unions; one additional incidence step converts density to total coverage. Countable relational neighborhoods yield countable reachability components; intersection relations of open covers give disjoint clopen blocks. P22's minimal rectangles feed this decomposition; P34/P35 use the finite dense-union compression. These are precise separate hypotheses, not a proof of general P34/P35. See [RelationalCertificates](../solved/derived/RelationalCertificates/README.md).

## Exact finite-realizability principle

Define FiniteRealizable(K,C) := every finite list of constraints C_i has a common witness in K, and Realizable(K,C) := a single witness in K satisfies all C_i. The implication between them is equivalent to a finite obstruction for inconsistency. For all closed constraints this characterizes compactness (verified in ConstraintCompression, CI 48449352359). In fibers the same principle applies with K=p^{-1}{y}. This is the classical finite intersection property; no new axiom of ZFC or universality claimed. For P22, integer codes on countable clopen blocks and subtraction of finitely many earlier closed traces yield verified locally finite refinements (same CI). This complements, but is not identical to, countable star compression, cardinal chain conditions, and ordinal rank descent. Distinguish global realization from local witnesses that may not fit together (fan example, lower-density obstruction).

## Cardinal pruning and existential intersection calculus

P31 now has an affirmative written proof and verified structural theorem (CI 48450199318): downward pruning to nonempty interior cones preserves every rank using three ordered points in a convex cone; incompatible nodes induce disjoint nonempty opens, hence CCC compresses antichains to countable families. This is cardinal compression, not an application of compactness. The same CI proves the exact compact-fiber equivalence p(intersection C_i) = intersection over finite F of p(intersection_{i in F} C_i) for every closed family, including the empty finite set. A closed map with compact fibers then transfers compactness of the base by two-stage constraint realization. See [P31](../solved/P31/README.md) and [RelationalCertificates](../solved/derived/RelationalCertificates/README.md). Distinct compression modes: finite realizability, cardinal bounds, countable connected components, ordinal budgets; no single universal axiom established.

## Chain-fiber compression and trace preservation

[CI 48452236510](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48452236510) verifies a second use of the CCC incompatibility principle (P30): large vertical sections of a product-order chain produce disjoint nonempty intervals, hence countably many exceptional coordinates. A countable chain cover of a CCC LOTS square forces countability. This is the same cardinal obstruction mechanism as P31, with different witnesses. Gamma covers compress arbitrary covers through finite unions. Category traces require dense witness preservation, not merely finite consistency; open/closed embeddings discharge it. Feeble compactness gives 3-star domination, while the precise two-star obstruction remains infinite crossings. See [relational archive](../solved/derived/RelationalCertificates/README.md). These are verified transfer laws, not a new independent axiom of set theory.

## Monotone hereditary compression

Eleven verified results (CI 48453591040, 48453759493) unify P10–P14 through countable cover compression, convex neighborhood tests, and preservation of refinements. Perfect Lindelöf spaces are hereditarily Lindelöf; regular hereditarily Lindelöf spaces are perfect. Countable separating tests in GO spaces yield countable local bases (convexity plus fixed open one-sided rays). A monotone countable refinement operator compresses any family of neighborhood pairs into countably many compatible representatives (Gruenhage Theorem 2.1). With the published first-countable Lindelöf GO theorem this gives five numbered answers, including two equivalent to SH. See [proof and provenance](../solved/derived/RelationalCertificates/MonotoneCovering.md). This is another precise witness-compression law, not an additional foundational axiom.

The final CI 48454413055 links the category and monotone cover layers: weak perfection forces singleton G-delta tests, hence first countability in GO spaces. The P14 wrapper combines perfect hereditary trace compression, countable local bases and the published Gruenhage implication. No universal equivalence of all compression mechanisms follows.

## Local-to-global gluing with controlled multiplicity

Three point-countable base results (CI 48455734348) and four disjoint category gluing results (CI 48456346834) give a further shared mechanism: preserve a countable local certificate by controlling the number of active carriers per point, rather than bounding the global index set. Pairwise intersections preserve point-countability; disjoint open carriers permit synchronizing all countable G-delta tests, even across uncountably many carriers. P21 needs the separating family; P26 needs dense traces with the appropriate carriers. Five D-kernel results (CI 48455994841) give exact perfect-map D invariance (T1 domain), using compact fibers only in the lifting direction. Closed-map images of closed discrete kernels do not require compact fibers. P52 is a published counterexample to a universal extent bound even under star-Lindelöf plus (a); see [P52](../solved/P52/README.md). This distinguishes cardinality of chosen witnesses from global extent. No universal compression axiom or new original full solution claimed.

Final star-kernel CI 48456719340: seven audited results establish that disjoint open expansion is the additional separation witness needed to bound extent by countable star kernels; D plus countable extent gives actual countable subcovers, while star kernels alone do not. Closed-map transport is reusable for D, discrete star-Lindelöf, and (a) with dense lifting. This narrows P36–41 and P48/P50, without deciding them.

## Compact active-index realization and extension carriers

Two independent applications of a common witness carrier abstraction are verified. P38: intermediate subspace containing a countable dense product carrier is star-Lindelof; one closed slice preserves a prescribed trace, CI 48457937593. P26: compact active index sets K_x and closed decreasing constraint sets C_n(x) allow existential witness selection to commute with a countable intersection, CI 48458698678. This reuses the exact finite-realizability calculus rather than postulating a new axiom. Point-finite gluing is a discrete compact-index case; mere countability is insufficient. The previous disjoint witness theorem recovers Bennett–Hosobuchi–Lutzer Lemma 2.2; the meager countable pi-base diagonal selection recovers the related published category mechanism. P38 and P26 general questions remain unresolved.

## Maximality as witness compression

CI 48459011983 verifies maximal independent domination for arbitrary covers, independent -> local closed discrete kernel for T1 open covers, and countable extent -> discrete star-Lindelof. This is the classical extent bound reconstructed as Zorn saturation of compatible witnesses; with feeble countable-star compression it excludes countable-extent counterexamples to P34/P35. It complements finite realization on compact fibers and countable multiplicity, and requires no new foundational axiom.

Countable compactness weakening (CI 48459265519): the order of the test family matters. Countable cover compactness of a trace K is exactly finite-to-global realization for countably indexed closed constraints. G-delta carrier synchronization uses this weaker law on each active-index fiber. This is an exact classical compactness duality, not a new axiom; the proof reuses the previous finite-realizability framework.

## Exact distinctions in the realization hierarchy

CI 48460465048: finite fibers iff arbitrary (not necessarily closed) finitely compatible constraints are globally realizable. Compact fibers correspond to arbitrary closed constraints, countably compact carriers to countable closed constraints. Finite open images preserve G-delta tests and hence weak perfection under continuous surjections. CI 48460724096: the AC product obstruction depends precisely on discreteness of the factor, not on presence of convergent sequences. Arbitrary fan compact traces have finite support; any nonisolated point yields a closure witness that escapes every compact trace. For compact factors the universal AC product criterion is finiteness, while WAC is preserved by perfect surjections under the previous regular Hausdorff hypotheses. These are exact structural laws, not a new universal foundational axiom.

## Relative witness carriers (P38)

CI 48461133601 verifies that a closed trace in a star-Lindelof space has relative star compression, preserved by continuous images; and that the compact punctured-layer construction has star-Lindelofness exactly when its trace in the compact carrier has relative star compression. Together with standard compactification, this gives an exact written reformulation of P38: the admissible spaces are precisely those admitting a compact Hausdorff embedding with countable relative star witnesses. No density/weight premise in this reformulation; existence of such a carrier is still the obstruction. This parallels finite closed-test compatibility: witnesses may be in an auxiliary carrier rather than the original space, but their relative incidence with the original trace must be preserved. The P39 normal case requires a distinct argument.

## Full numbered P26 solved by ordered dense-trace repair

The verified theorem `OrderedCategory.P26_hereditary` (CI 48463471888) combines previously separate mechanisms: maximal independent carrier selection, disjoint G-delta gluing, finite-level exception control and order-convex bracketing. Even when no single point realizes all decreasing dense open constraints in the subspace, one can repair the intersection by disjoint samples at successive levels. Let E=intersection V_n, B=union D_n with D_n⊆V_n. Then R=E union B=intersection_n [V_n union (B minus V_n)], where B minus V_n is a finite union of G-delta traces of earlier samples. Density follows by choosing three distinct points in a convex neighborhood missing E, and excluding the two outer points at a sufficiently late level; maximal carriers force a sample between them. This gives an ambient G-delta dense in the closed trace and proves hereditary weak perfection for every GO-space. Stronger: any GO subspace of any weakly perfect T1 space is weakly perfect. [Proof and verification](../solved/P26/README.md). This is an exact repair law, not an added foundational axiom; earlier P26 unresolved entries are superseded.

## Countable boundary repair (P29)

The P26 ordered repair mechanism extends to a complete written characterization of countable-tree branch orders in R: delete countably many boundary points to obtain an ambient G-delta. The necessary direction uses convex cylinder interiors, maximal chain realization and two-sided rational tests. The reverse direction isolates exceptional points as singleton cells, partitions open test carriers into compactly contained small convex cells, and applies the earlier compact consistency theorem to each nested branch. Nine audits passed CI 48466298369; [P29 proof and formal boundary](../solved/P29/README.md). This is a specific equivalence, not a general new axiom.

### Countable tree realizations and layer assembly

P29: exact countable convex-carrier characterization, explicit tagged tree, maximal-chain realization and lexicographic comparison (CI 48467364459). The necessity crosswalk from arbitrary ordered trees is written. P52: verified compact-layer star witnesses, finite-per-layer kernel assembly and absolute star transfer (CI 48469312657). These are two uses of local finite certificates plus global realization; P52 still needs a concrete large-extent space.

## Convex quotient and grafting as composition principles (P28)

P29 now has its integrated original ordered-tree iff, CI 48476586732. P28 height-two exact criterion, CI 48477458303, is a different form of fiber decomposition: the quotient and fibers are tested for avoidance of the original order, not merely cardinality. General grafting replaces each fiber by a local tree with sibling avoidance, so the fiber itself may contain copies of the whole order. This is the natural next composition law. In a mixed construction a fiber avoiding A may be represented trivially by one-level leaves, while a fiber in P29's class may use a countable tree when A is uncountable. The resulting classification need not be restricted to countable trees. No general P28 classification is asserted.

## Diagonal separation by countable order cuts (P27, written reduction)

Lindelof + small diagonal + convex neighborhood base gives a countable convex cover separating uncountably many pairs from any uncountable off-diagonal set. Pairwise nonoverlapping nontrivial closed order intervals must therefore form a countable family (each convex cover member contains at most one separated left endpoint). Maximal disjoint closed intervals with endpoints in any subset give countable cofinal/coinitial probes (adjoin singleton extrema when present). For each convex cover member V use cofinal probes of its downward hull and coinitial probes of its complement. Each separated ordered pair x<y crosses some a<b in this countable family. For uncountably many pairs a fixed a<b works; the two strict rays (-∞,b), (a,∞) cover and separate those pairs. This proves small diagonal in the coarser order topology, which remains Lindelof. Bennett–Lutzer (1997), Thm 4.1, gives metrizability of the coarser LOTS; its G-delta diagonal persists in the finer GO topology. Regular Lindelof gives paracompactness; Lutzer (1971), cited in the 2002 survey Thm 5.1(b'), then gives metrizability under p-embedding. The last two literature implications have not been formalized. Gruenhage arXiv:math/9910153, p.10, remark after Prop 3.1, attributes the general Lindelof GO G-delta conclusion to Bennett–Lutzer, although the 2002 survey Q5.6 still asks the exact P27 question. Prior-art status uncertain. Formal cut transfer pending CI 48480162033.

### Verification update

Both new composition mechanisms passed CI 48480162033 and were archived in main ca72e3e560d4f702c812079a619fe9131d8708e3. Seven Graft and seven DiagonalRepair audits, standard axioms only. [P27 proof](../solved/P27/README.md). Grafting is a global branch-realization principle; countable ray compression is a global separation principle. Both use the same local-certificate/global-reconstruction architecture, but no universal equivalence or new foundational axiom is claimed.

## Countable coordinate blocker closure and petal realization (P35)

[CI 48485220106](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485220106) SUCCESS: countable_roots, disjoint_sequence, avoid_finite, realize_petals, compatible_petals, root_center, finite_cylinder_stars, twoStar_of_trace, twoStar_continuous_image. Local finite conflicts generate a countable closed coordinate set; disjoint petals allow countably many finite certificates to be jointly realized; compactness of the root cover yields finitely many double-star witnesses. The mechanism combines finite conflict elimination with full countable fiber traces and compact compression, without separability or countable extent. [P35](../solved/P35/README.md) uses external classical compact group representation and completion results. P34 general CCC pseudocompact spaces not resolved by this argument.

## Coordinate certificates: reconstruction and obstruction

The same finite-coordinate mechanism has opposite applications. For P35/P34, countable-coordinate trace realization enables finite double-star compression; P34 exact fiber criterion verified CI 48490262673. For P1011(a,c), countably many finite-prefix functions realize every finite diagonal pattern while a singleton-support condition creates uncountably many disjoint off-diagonal open sets. P1011(a) and ordinary P1011(c): verified negative ZFC answers by the concrete compact inverse semigroup of five-element matrix units with singleton-supported off-diagonal elements. [CI 48490684882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882) SUCCESS, 17 standard-axiom audits, exact main archive 3c91ba487751d95c311dcf7d6365f1328d3f7e5e. Both CCC and separability of C fail to transfer to S, even with all maximal groups trivial and E separable Lawson. The hereditary (c) and general (b) were subsequently verified, and (d) has a written answer with partial formalization. This is a concrete limit of local-to-global transfer, not a new foundational axiom.

## Compact lifting: finite constraints and countable closure

[CI 48582027496](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48582027496) SUCCESS, job 149278081448, source commit ebb559d699f09aabb1a71079763025826ffecbcb, blob 9702ac6cab8f1b7f59c858689cc1a7039e636ec7, archived byte-identically in main 4322273b2bdec6540de4e4c961a721f480ada93b. Twelve CompactLifting audits use only propext, Classical.choice and Quot.sound. No errors or warnings. The binary switch tower shows that finite constraints compress to a single maximum active index while universal countable realization precisely detects countable compactness. In the skeletal case, pseudocompactness provides a weaker interior-based closed-sequence intersection criterion, sufficient for countable coordinate lifting and finite double-star compression. This reuses P35 and the gated P34 examples. [Detailed proof](P34-gated-and-skeletal-quotients.md). No universal axiom or full P34 solution is asserted.


## Saturated countable tests under closed quotients (P365, written candidate)

The universal fiber operation V=Y\p(X\U) preserves openness for closed p. For a continuous closed surjection and D⊆Y, Gdelta status of p^-1 D iff Gdelta status of D. This uses gdelta_sequence and gdelta_preimage, not an arbitrary image theorem. Applied to equality of two compact factors' observations, it excludes a nonmetrizable common Hausdorff quotient when the product is perfect (Sneider external). The same cycle uses monotone_self_ge to rule out bounded self-copies in wellorders, not proper-subset rank descent. See [proofs and limitations](ch16-common-quotient-and-P28-cofinal.md); Lean CI 48612187589 pending. No general P365 or P28 claim.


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


## Exact target-retract transport (P65–P67)

Reuse compact-family observations: postcomposition pulls [H,W] back to [H,k^-1 W]. The initial pullback of greatest splitting is splitting because composition preserves joint continuity. A continuous left inverse gives exact induced topology via preimages in both directions. Concordance descends along target retracts, and nonconcordance ascends. Not an equivalence between concordance of retract and whole. [Proof and counterexample](../solved/P65-P67/README.md).
