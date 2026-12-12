# P92 — actual incidences, variable ranks, and Baire compression

Starting remote commit: 8188fbc8566b8e5951fa469341b4036f9acb3d11.
This continuation reuses, rather than reproves, the relative-G_delta point theorem and the finite-transversal recovery at exact audited SHA 1a11435eb1c48174ccffda556b2dc531217f70ad.

## Original statement and conventions

Liu and Tanaka, *Spaces and mappings: special networks*, in Open Problems in Topology II, printed p.26, Problem 10, marginal 92: does a continuous open and closed surjective image of a weakly first-countable space remain weakly first-countable? The parenthetical compact-source case is a separate subquestion. The chapter's printed p.23 imposes regular T1 spaces and continuous surjections. Both page images were checked in the [publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=36) (zero-based PDF indices 35 and 38). Thus Hausdorff separation and regularity are legitimate original hypotheses, but compact fibers, relative G_delta points, Baire regularity of rank fields, and countable pi-weight are not original hypotheses.

The preceding manuscript [P92-sharp-incidence.md](P92-sharp-incidence.md) proves the relative G_delta point regime without compactness. Its finite rank criterion uses the range of a convergent sequence rather than a specified subsequence. Make this distinction explicit. Write F_y=f^{-1}(y), and for g tending to y write L_r(g) for limits in F_y of sequences h with f(h_n) in range(g). Write L_s(g) for limits of lifts of an actual subsequence of g (strictly increasing indices).

If y is not in range(g), L_r(g)=L_s(g). Indeed, from h_n tending to x in F_y, the images tend to y. For every finite initial segment of g, the set of its values is closed and misses y, so all sufficiently late h_n have images outside it. Recursively choose a subsequence of h with image indices strictly increasing in g, by choosing the next h-term beyond both the preceding h-index and the finite g-prefix. Conversely a subsequence lift is a range lift. If y occurs infinitely often in g, both sets are the full fiber by constant lifts. If y occurs finitely often but at least once, the range version can incorrectly include all points by a constant lift at y. In that case L_s(g) is the range-lift set for any tail omitting all occurrences of y. Consequently the UNIVERSAL finite-transversal and rank-hit criteria, quantified over every g tending to y and hence over tails, are unchanged. Individual L_r and L_s must not be silently identified in the finite-occurrence case.

## A. Compact case: primary-source boundary and a conditional complete answer

Arhangel'skii and Buzyakova, *Sets and points of countable weak character in compacta*, Topology Proceedings 31 (2007), 419–430, [Question 2.17, p.429](https://topology.nipissingu.ca/tp/reprints/v31/tp31202.pdf#page=12), explicitly asks whether every nonempty weakly first-countable compactum has a point of first countability in ZFC. The primary PDF text was retrieved. The screenshot endpoint for this PDF failed; no claim of inspecting that particular page image. Searches of the exact question and later weak-first-countability literature did not locate an unconditional resolution; this is not a proof that no resolution exists.

There is a precise positive conditional transfer. Alan Dow, *An introduction to applications of elementary submodels to topology*, Topology Proceedings 13 (1988), 17–72, [Theorem 6.3(iii), pp.62–63](https://topology.nipissingu.ca/tp/reprints/v13/tp13102.pdf#page=47), proves under the Proper Forcing Axiom (PFA) that initially omega_1-compact spaces of countable tightness have a first-countable point. The theorem's full text was checked (PDF screenshot failed). A compact Hausdorff weakly first-countable F is sequential, hence countably tight. For completeness, every point of the transfinite sequential closure of A lies in the closure of a countable subset of A: induct on the stages, and at a successor stage use a countable union of countable witness sets for a convergent sequence. Sequentiality makes the eventual sequential closure equal the ordinary closure.

In the compact P92 variant, every nonempty fiber F_y is closed compact and weakly first-countable by closed restriction. Under PFA, Dow's theorem applied to F_y supplies a first-countable point, hence a relative G_delta point. The previously audited relative-G_delta theorem (ClosedRelativeLift.lean) then gives a weakly first-countable Y. Thus the entire compact variant is affirmative under PFA. This is a conditional literature transfer through the project's prior theorem, not an unconditional closure or new set-theoretic result. The same argument applies under PFA to initially omega_1-compact fibers in the general case, by Dow's theorem. Conversely, a compact counterexample in ZFC would supply a nonempty compact WFC fiber without a G_delta point, by the previous relative-mark theorem. No converse is asserted.

A map-specific route cannot simply impose a G_delta point in every fiber by the fact that f is open and closed: for any compact WFC F, projection F times a singleton onto that singleton is open and closed, with fiber F. Thus such a universal assertion would actually solve Question 2.17. Even restricting to a nonisolated image point does not obviously avoid it: F times a convergent sequence has a WFC product (proof in section D below), and projection is open, closed and has fiber F at the limit. A map-specific method must exploit incidence, not claim that every such fiber acquires a G_delta point.

## B. Exact arbitrary-rank incidence: no finite support required

Fix the actual decreasing countable weak sets B_n(x) of a Hausdorff WFC source X and a continuous surjection f. For H subset F_y and any function r:H→N, put

    W(H,r) = union_{x in H} f[B_{r(x)}(x)].

The new exact incidence identity for a fixed g is

    H intersects L_r(g)  iff  for EVERY function r:H→N,
                               W(H,r) intersects range(g).

Forward: a convergent lift at a point x of H eventually belongs to every assigned weak neighborhood of x, so it hits the rank r(x). Reverse: if no x in H admits a convergent lift of the range, then for each x some B_{r(x)}(x) misses f^{-1}(range(g)). Otherwise choosing one point from each B_n(x) produces a convergent lift. Choose these bad ranks simultaneously; their image union misses the range. This works for infinite H and empty H, and makes the distinction between a uniform integer n and an arbitrary rank function essential. No finite pigeonhole principle is used for infinite supports.

Every continuous CLOSED surjection from a WFC source to a Hausdorff Y has H=F_y hitting every L_r(g). If y occurs in range(g), constant lift suffices. Otherwise f^{-1}(range(g)) is nonclosed, because its image is precisely range(g), nonclosed by convergence to y outside it. Sequentiality gives a sequence in the preimage converging outside it. Continuity and the fact that range(g) union {y} is compact closed force its limit to lie over y. In particular every arbitrary-rank union on the whole fiber is a sequential neighborhood of y: it hits each convergent sequence, and applying the same hit test to a subsequence wholly outside proves eventual membership.

**Exact characterization.** Under these closed-map hypotheses, Y is WFC iff there exist, for each y, countably many rank assignments r_{y,n}:F_y→N, which may be taken pointwise nondecreasing, such that for every open U containing y some W(F_y,r_{y,n}) is contained in U.

Necessity: if D_n(y) are a decreasing countable weak base on Y, every D_n(y) is a sequential neighborhood. Its preimage is a sequential neighborhood at each x in F_y, by continuity. Any sequential neighborhood at x contains some B_k(x), because choosing points outside it at all ranks would yield a convergent sequence outside. Choose the ranks for D_n(y), and take their finite pointwise maxima to arrange monotonicity. The rank unions are contained in D_n(y), giving local cofinality.

Sufficiency: let W_n(y)=W(F_y,r_{y,n}). These contain y, are decreasing, and refine every open neighborhood. Conversely if a subset U of Y passes the W_n test at each y in U, for every x in f^{-1}(U) the same witness rank at x gives B_{r_{f(x),n}(x)}(x) contained in f^{-1}(U). Thus the preimage is open by the actual weak-base criterion, and U is open by quotientness. Alternatively, each W_n is a sequential neighborhood by the closed-map argument, and sequentiality of the quotient gives the open-set converse. The formalization uses the latter direct observation principle and proves the complete open-set criterion. This is an exact reformulation in the source's rank functions, not a proof that countably cofinal assignments always exist.

The common-integer simplification can fail in an entirely ordinary compact metric example. Take X=[0,1]^2 with projection onto the second coordinate Y=[0,1]. Choose distinct horizontal points t_j=1/(j+1) for j≥1. At (t_j,0), assign B_n=X for n≤j and thereafter take shrinking metric balls (intersected with X) tending to that point. At other points take ordinary metric balls. These are genuine decreasing countable neighborhood bases at every point, hence a valid weak base. For every n, some j≥n has B_n(t_j,0)=X. The common-rank image union over the fiber F_0 is therefore Y at EVERY n, and cannot refine any proper neighborhood of 0. This is one compact open/closed map, not different maps per rank. Variable ranks repair it (e.g. at (t_j,0) advance j additional ranks before shrinking). A fixed singleton mark still works here; the example refutes uniform rank over all centers, not P92 or the existence of a finite transversal.

**Countable support with a domination budget.** Suppose a countable nonempty H_y enumerated as x_i (repetitions allowed) meets every L_r(g). For each open U containing y choose thresholds a_U(i) so B_{a_U(i)}(x_i) subset f^{-1}(U). If there is a function d_y in N^N eventually dominating every a_U, the countable observations

    V_n(y) = union_i f[B_{d_y(i)+n}(x_i)]

are decreasing sequential neighborhoods (the support hits every actual limit set) and refine every open U: the finitely many indices where d_y fails are handled by adding a single sufficiently large n. The direct open-set criterion follows as above using the sequentiality of Y, even if H_y is not all of F_y. This is a different sufficient budget from a fixed finite support. In particular it applies if the character of y is less than the bounding number b: choose a local base of size less than b, choose its rank profiles, and apply the definition of b. The theorem is in ZFC with this explicit cardinal inequality; it is not asserted that all original fibers have countable transversals or that their rank profiles are bounded. The Lean theorem dominated_support_weak_base formalizes the full weak-base conclusion from eventual domination, not the cardinal-arithmetic corollary.

**Next missing step for this route:** produce a countably cofinal family of rank assignments (or countable hitting support with the domination budget) from open/closedness itself. A single dense set of possible centers or a common-integer budget does not do this. The exact rank identity locates the remaining uniformity problem rather than exchanging its quantifiers.

## C. Direct weak-base recovery by Baire incidence windows

This is a second, independent route; it does not need a fixed support meeting all limit sets, nor a countable transversal. For fixed y suppose the fiber F=F_y is nonempty Baire and has a countable pi-base of nonempty relatively open windows P_k. Each window is the trace of an ambient open O_k. For every open U containing y and rank n define the ACTUAL good-center set

    C_n(U) = {x in F : f[B_n(x)] subset U}.

Assume these good-center sets are relatively closed. It suffices, for example, that for every z in Y the actual incidence column

    E_n(z) = {x in F : z in f[B_n(x)]}

is relatively open: C_n(U) is the complement of the union of those columns for z outside U. This assumption is about the real incidence, not its closure.

Define the observations W_{n,k}=union_{x in P_k} f[B_n(x)].

1. Each W_{n,k} is a sequential neighborhood of y. For every g tending to y, the localized open-map lift theorem gives L_r(g) dense in the fiber (proof below); choose a limit in P_k, and use its assigned weak neighborhood at rank n. Thus every g hits W_{n,k}, and the universal tail/subsequence test gives eventual membership.
2. The C_n(U) are increasing and cover F by the source weak-base local test applied to f^{-1}(U). Baire's theorem gives a nonempty relative interior of some C_n(U). Choose P_k inside it. The corresponding W_{n,k} is contained in U.
3. The countable family of all pairs (n,k) thus consists of sequential neighborhoods and refines every open neighborhood. Enumerate it and take successive finite intersections, retaining both properties and making it decreasing. For all y, these intersections give the genuine weak-base criterion, since Y is sequential as a quotient of X. This proves WFC of Y. No assumption that the same point occurs in different windows or ranks, and no finite transversal.

Localized lift proof (for completeness of this new composition): fix an ambient open O meeting F, choose x in O∩F and a closed neighborhood C of x inside O by regularity. If y occurs in g, use constant lift. Otherwise x lies in the closure of A=C∩f^{-1}(range(g)): each open neighborhood of x intersected with int(C) has an open image containing y, hence hits the range. But x is not in A. By sequentiality choose a sequence in A converging outside A, necessarily to z in C and with f(z)=y, using the closed compact set range(g) union {y}. Hence z∈O∩F. Closedness of f is not needed for this local-lift argument, only openness. The entire Baire composition, including actual local lifts and the open-set test, is submitted in BaireIncidenceRecovery.lean.

A further weaker written version uses category rather than requiring closed good-center sets. Suppose all C_n(U) have the Baire property in F and for every n and every g→y, the union of E_n(z) over z in range(g) is nonmeager in EVERY nonempty relative open subset of F. For each P_k put

    M_{n,k} = {y} union {z : E_n(z) intersect P_k is nonmeager in P_k}.

The countable union over a sequence range being nonmeager in P_k implies some individual column is nonmeager there, so M_{n,k} hits all convergent sequences. Since the C_n(U) cover a nonempty Baire space, some C_n(U) is nonmeager; its Baire property makes it comeager on a nonempty relative open O. Choose P_k⊂O. Every column for z outside U misses C_n(U), hence is meager in P_k. Thus M_{n,k}⊂U. The same finite-intersection recovery works. This is a written conditional theorem; the stronger closed-good-set version is the Lean target.

The missing premises are real. Even on the metric square projection in section B, choose an arbitrary subset A of the horizontal fiber, and let B_0(x,0)=X for x in A and a small ordinary metric neighborhood avoiding vertical coordinate 1 otherwise; continue at later ranks with sufficiently small shrinking balls. Then E_0(1)=A. Taking A nonopen refutes automatic open incidence of an arbitrary weak base; taking A without the Baire property makes the corresponding C_0(U) fail the Baire property for suitable U (e.g. a proper initial vertical interval containing all the small balls). This does not refute existence of a better rank field. Density of L(g) alone also does not prove that the countable union of incidence columns is nonmeager (a dense set can be meager). That last statement is a logical obstruction, not an exhibited compact P92 counterexample.

**First missing lemma of the Baire route:** from the original assumptions produce a weak-base rank field whose good-center sets have sufficiently regular category behavior, with the actual rank-hit sets nonmeager in every selected window; or find countably many windows adequate for the local cofinality test without a global countable pi-base. Compactness gives Baire, but neither the rank-field regularity nor a countable pi-base in an arbitrary fiber has been established. This route is distinct from the finite-transversal approach.

## D. Same-map realization of lift-limit families

A useful realization theorem isolates which combinatorial obstructions can genuinely occur inside a single compact open/closed map.

Let F be nonempty compact Hausdorff WFC, with a countable pi-base, and let A_j (j in N) be countable dense subsets of F. There is a compact Hausdorff WFC X and a continuous open closed surjection onto the ordinary convergent-sequence compactum S=N union {infinity}, with F as the fiber at infinity, and for every j a subsequence g_j of the isolated levels tending to infinity such that

    L_s(g_j) = L_r(g_j) = sequential_closure_once(A_j) in F.

Proof. Enumerate A_j. Partition N into infinitely many disjoint infinite rows I_j, and enumerate their terms in increasing order. At level i in I_j choose a nonempty finite subset K_i of A_j containing at least the first i terms of its enumeration and one point of A_j in each of the first i nonempty pi-base windows. (Finite or repeating enumerations are allowed.) Put X=(F times {infinity}) union all K_i times {i}, in F times S. It is closed: any missing point is in an isolated layer outside a finite closed subset. Thus compact Hausdorff. Projection is continuous, onto, closed. It is open at isolated levels. If an open set of X contains (x,infinity), it includes the trace of U times a tail for an open U of F containing x. Pick a pi-window contained in U. Every sufficiently late K_i hits that window, regardless of j, so the image contains a tail of S.

For weak first-countability of the source, F times S is sequential: for sequentially closed H and compact C⊂S, the projection onto F of H∩(F times C) is sequentially closed by selecting second coordinates and passing to a convergent subsequence in compact metric C; hence closed by sequentiality of F. Vertical sections are closed. At a point outside H choose a closed neighborhood C of its second coordinate missing the vertical section and use the complement of this closed projection times int(C). This proves H closed. Products of the weak sets of F and the countable ordinary local bases of S are sequential neighborhoods refining the ordinary product opens. Sequentiality of the product proves their weak-base converse. Therefore F times S is WFC; its closed subspace X is WFC by the existing closed-restriction theorem.

A lift over row I_j has first coordinates in A_j, so its limit belongs to the one-step sequential closure of A_j. Conversely if a_n in A_j tends to x, recursively choose increasing levels i_n in I_j whose finite sets contain a_n (the enumerations eventually include each term). Then (a_n,i_n) tends to (x,infinity). This proves the exact equality for each g_j. All rows and all fibers belong to ONE map. For finitely many dense A_j the same construction works without a countable pi-base: interleave the finitely many rows, use increasing finite exhaustions, and take the maximum of the finitely many eventual hit thresholds for each open U.

Consequently, if a compact WFC F of countable pi-weight has countably many countable dense sets whose one-step sequential closures have no finite transversal, this construction realizes failure of the finite-transversal method for an open closed compact-source map. It would not refute P92, since S is metrizable. No such F is asserted here: in particular a first-countable point of F belongs to the sequential closure of every dense set, so this obstruction would require a fiber without any first-countable point. The conditional realization is a new exact reduction, not a construction of the missing F.

A concrete conditional stress test with nonnested L sets can already be made under b=c. Use the old Jakovlev-based compact F0=cl(A) with countable dense A and p not in sequential_closure_once(A), from [P92-sharp-incidence.md](P92-sharp-incidence.md). Take two disjoint clopen copies of F0 and use three dense countable sets: A on both copies; A plus p on the first copy and A on the second; A on the first and A plus p on the second. The finite-row realization gives L sets with equal closures but different actual membership of the two marked p's, including two nonnested L sets and a third missing both marks. This strengthens the even/odd control without claiming failure of every possible finite transversal. The construction is conditional on the published b=c example, not ZFC.

## E. Tool evidence and scope

The optional module at exact research-bridge-reformulation SHA c7091ec8b7937f80004d00e555ef52e1e5433f69 was executed unchanged, through [P92-ReformulationPacket.json](P92-ReformulationPacket.json). [Exact run 49009521140](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49009521140/job/150745018570), source SHA db08f769dbab5bffbf1aa5791beacc12a3fa8ef4, all ten module regression tests passed. The [actual complete JSON trace](P92-ReformulationTrace.json) was copied from the job log; original artifact id 16631289280. Three finite collisions were repaired by retaining actual_member, common_column, and minimum_transversal, respectively. The suggestion mode returned refine-fibers and finite-certificate, both proposed-not-proved. These are finite-input distinctions only: they supply no topological proof or actual finite transversal.

The existing legacy detector's finite-boundary rule is not applicable to arbitrary fibers or to the arbitrary-rank and Baire incidence statements. A finite boundary is not a finite lift transversal. Its current typed vocabulary cannot express category regularity, countable cofinality of rank functions, or the universal quantification over sequences with fixed map. No replay of the 100 queries or fake successful trace. The new results are manual proofs and submitted Lean modules.

## F. Current classification

No unrestricted ZFC answer to P92 yet. Compact variant: affirmative under PFA via Dow plus the earlier audited relative-mark theorem; no unrestricted proof. General variant: exact arbitrary-rank equivalence; dominated countable support and Baire-window sufficient criteria; same-map realization and counterexamples to shortcuts. New written arguments in sections B–D are not automatically formalized in full. Audit results for VariableRankRecovery and BaireIncidenceRecovery are recorded separately on their exact SHAs.

Next precise P92 target: derive a countably cofinal collection of rank assignments using map closedness and Baire/compact incidence, or exhibit an actual fiber and countable family of dense sets with no finite sequential-closure transversal. Return to the original open-set criterion after any such gain. Do not mistake the latter obstruction with metrizable target for a negative answer to the book.


## G. Return from the P86 reserve: compact-source stationarity is an exact alternative to finite transversals

The primary article Arhangel'skii–Buzyakova (2007), pp.420–421, defines a closed set C stationary at a closed subset F of a compactum X if C meets every noncompact set relatively closed in X minus F. The weak character of F in X is the least size of a family of closed stationary sets whose intersection is F. Their Theorem 1.1 concerns points; it does not assert that arbitrary closed subsets of WFC compacta have countable weak character. We use the published definition and prove the following map-specific transfer directly.

**Stationarity lemma.** Let X be compact Hausdorff sequential and F closed, with F⊂C. The following are equivalent:

(i) C meets every noncompact relatively closed subset of X minus F;

(ii) C hits the range of every sequence converging to any point of F;

(iii) every such sequence is eventually in C.

For (i)→(ii), a sequence outside C converging to x∈F also lies outside F; its range is closed in X minus F since its union with x is compact closed. Its range is noncompact, otherwise it would be closed in X despite omitting its limit. This violates (i). For (ii)→(i), a noncompact relatively closed set A⊂X minus F is not closed in X (compactness). Sequentiality yields a sequence in A converging outside A. Since A is relatively closed off F, the limit is in F, so (ii) yields the required hit. (ii) and (iii) are equivalent by the subsequence test. No ordinary neighborhood or closedness of the set of possible lift limits is assumed. For the definition of weak character, require C itself closed as well.

**Exact compact-source theorem.** Let X be a compact Hausdorff WFC space and let f:X→Y be a continuous closed surjection onto a Hausdorff space (in particular this includes P92's open/closed maps). Then

    Y is WFC  iff  every fiber F_y has countable weak character IN X.

Forward: choose a decreasing countable weak base D_n(y) on Y. Since Y is regular (compact Hausdorff), its closed enlargements cl(D_n(y)) still refine all open neighborhoods: first take an ordinary open shrink, then use the weak-base local test. Their intersection is {y}. Put C_n=f^{-1}(cl(D_n(y))). These are decreasing closed sets, contain F_y and intersect exactly in F_y. By continuity, every sequence in X converging into F_y has images converging to y and is eventually in C_n. The stationarity lemma gives stationarity.

Reverse: let C_n(y) be closed stationary sets with intersection F_y, made decreasing by finite intersections. Each such intersection is still stationary, since every stationary set containing F_y eventually absorbs all sequences converging into F_y. Let W_n(y)=f[C_n(y)]. They are decreasing and contain y. Every open U containing y has some C_n(y) contained in f^{-1}(U): otherwise the decreasing nonempty closed subsets C_n(y) minus f^{-1}(U) of compact X have a common point, contradicting the intersection F_y. Hence W_n(y) refine every U. For any sequence g tending to y, closedness and sequentiality of X give a range lift at some point of F_y (section B), and that lift is eventually in C_n(y). Thus W_n(y) hits every g, hence is a sequential neighborhood. The quotient Y is sequential; these countable decreasing sets give the full weak-base open-set criterion. No fixed finite set of lift centers is used. In fact the proof does not need openness in this equivalence; openness is part of the original problem and may be essential to prove its fiber premise.

**Equivalent closed rank-envelope form.** In the same compact-source case, the fiber condition is equivalent to existence of pointwise nondecreasing rank assignments r_n:F_y→N with

    intersection_n cl_X( union_{x in F_y} B_{r_n(x)}(x) ) = F_y.

Every such closed rank envelope contains F_y and eventually absorbs sequences converging to any x of F_y, since it contains that x's marked rank. Hence it is stationary. Conversely, a closed stationary C_n containing F_y contains some B_k(x) for every x∈F_y, by the no-sequence test. Choose k separately for each x and n, then take finite pointwise maxima to make the rank assignments nondecreasing. Their closed rank envelopes lie in the corresponding C_n, and contain F_y, giving the intersection identity. Equivalently it is enough to exclude each point of X minus F_y from some closed rank envelope. Compactness then supplies the uniform containment for whole open sets. This is a source-only point-separation target, not the original finite-transversal quantifier.

The distinction from the earlier closure failure is crucial: here taking the closure of an actual union of weak sets can only ADD sequential hits already certified at actual centers; countable intersection and compactness provide the required smallness. We do not replace real membership in L(g) by membership in its closure.

There is a real obstacle to asserting this condition for arbitrary closed subsets: Arhangel'skii–Buzyakova Theorem 2.2 (pp.423–424) proves that a sequential compactum in which every closed subset has countable weak character is perfect. In a compact Hausdorff space perfection makes every singleton G_delta, hence first-countable. Under b=c the published Jakovlev compacta are WFC and not first-countable, so in those models some closed subsets necessarily lack countable weak character. This refutes the naive arbitrary-closed-subset lemma conditionally; it says nothing yet about which subsets can occur as fibers of OPEN maps to Hausdorff spaces. Primary full text checked; screenshot of that source failed as stated above.

A more concrete test of the open-map condition: collapsing any closed F to a point gives a closed quotient in the compact Hausdorff case, but is generally NOT open. Indeed if F has at least two points, one of which is a boundary point, choose an open neighborhood of another point with closure missing that boundary point; its saturation contains F but is not a neighborhood of that boundary point, since outside-F points near the boundary point were not in the original open. Thus the arbitrary closed-subset obstruction cannot just be turned into an open-and-closed P92 counterexample by collapse. This is precisely where the map structure must enter.

New Lean target CompactFiberStationarity.lean proves the actual subsequence recovery lemma (section A's range/subsequence distinction when the limit is absent), stationary_iff_hit, compact_closed_nested_cofinal and compact_fiber_weak_character_iff with the actual weak-base definition and compactness. The rank-envelope equivalence and published obstruction above are written. The latter is conditional, not a ZFC counterexample.

**Updated first missing compact lemma:** prove that a fiber of an open continuous surjection from a compact Hausdorff WFC space has countable weak character in the ambient source; equivalently construct countably many variable-rank closed envelopes whose intersection is exactly the fiber. If this fails, an actual compact open/closed map with such a fiber is a counterexample to P92, by the exact theorem. This is now an alternative to attempting a fixed finite transversal or a relative G_delta point.


## H. Exact audit evidence (completed)

All 15 named declarations across the three new modules passed the pinned Lean/mathlib compiler with warnings as errors and exact named axiom allowlists. Only propext, Classical.choice and Quot.sound occur. The initial failed runs were elaboration or strict linter errors; no mathematical premise was added or audit weakened in the fixes. The source blobs below were verified unchanged at the current checkpoint.

| Module | Exact source SHA | Source blob | Named reports | Exact audit |
|---|---|---|---:|---|
| VariableRankRecovery | `678c57806a756cc0419eb224ae27445b6bd91920` | `6ea0fe4b958da46f93198e83a062cd51612ce7ff` | 5 | [49011350779](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49011350779/job/150751170090) |
| CompactFiberStationarity | `d27eddfa03bcb13835c71d0a3ab57be5feb023a9` | `35a3de50513596e41d7976cfe92ed342bae463f1` | 4 | [49012201880](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49012201880/job/150753912401) |
| BaireIncidenceRecovery | `e2140b7784ad25c7d0d9f8671067a347e54fe788` | `7956f1c0bd307931357f6040d4f8774cee506375` | 6 | [49012254640](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49012254640/job/150754087204) |

VariableRankRecovery certifies actual arbitrary-rank incidence, closed range lifts, the entire weak-base open-set recovery, both directions of the countably cofinal rank characterization, and the dominated-support theorem. BaireIncidenceRecovery certifies all six declarations including the actual open-map localized lift, Baire local cofinality and full conditional weak-base conclusion. CompactFiberStationarity certifies actual subsequence recovery, both directions of stationarity versus sequence hits, compact closed-set cofinality and both directions of the compact-source fiber weak-character characterization. The written PFA transfer, category-generalization, compact rank-envelope equivalence, same-map realization, and counterexamples are not claimed wholly formalized. P86 reserve is written only. No new original-scope ZFC closure; no main promotion.
