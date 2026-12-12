# P92 compact — upper Vietoris recovery and adapted fiber ranks

Starting remote SHA: 8fbd77a93be864a72cbda091fe129f4f1ecca092. The pinned detector checkout is 4be300d2da129fbe94db4cf3f7caf4461adc18f9. This unit leaves P42, P86, m460 and main unchanged. We reuse the already audited compact_fiber_weak_character_iff and the prior conditional PFA result; neither is counted as a new theorem here.

## 1. Actual Vietoris structure of the partition

Let f:X→Y be a continuous open surjection, X compact Hausdorff WFC, Y Hausdorff. The map is closed. Write F_y=f^-1({y}). For any subset C of X define

    H(C) = {z : F_z intersects C} = f[C],
    T(C) = {z : F_z subset C} = Y minus f[X minus C].

For open U, H(U) is open by openness and T(U) is open by closedness. For closed C, H(C) is closed by closedness and T(C) is closed by OPENNESS. Thus the fiber map into the Vietoris hyperspace of nonempty compact subsets is continuous. It is injective because distinct fibers are disjoint and nonempty; compact-to-Hausdorff gives an embedding. In particular the actual family is a compact subspace of the hyperspace. This does not give it a weak base.

Every open neighborhood of F_y in the hyperspace is a finite combination of lower-hit and upper-containment observations. This yields pointwise and finite separation, but not a countable family of weak observations. More explicitly, for any compact K subset Y minus {y}, f^-1(K) and F_y are disjoint compact closed sets. Normality yields an open U containing F_y with closure disjoint from f^-1(K). For each x in F_y choose a rank r(x) with B_{r(x)}(x) subset U. The closed rank envelope C(r)=closure(union_{x in F_y} B_{r(x)}(x)) contains F_y and is stationary at F_y by the prior sequential-hit criterion; it avoids f^-1(K). This works for all finite tests simultaneously. Combining finitely many assignments by pointwise maximum makes their envelope smaller than each original envelope. The missing step is countably many such assignments separating ALL other fibers, not compactness of a single fiber or finite compact-test coverage.

The following new lemma changes the required separation from every external point to just one point per external fiber.

## 2. Upper Vietoris stationarity, and the saturated inner core

**Lemma 2.1.** A compact T1 WFC space is sequentially compact.

Proof. Suppose a sequence g has no convergent subsequence. Every subset A of its range must be closed. Otherwise weak first countability implies a sequence h in A converging to x outside A (the already audited nonclosed_sequence). For any finite initial segment of g, its intersection with A is finite closed and omits x, so sufficiently late h-terms avoid it. Recursively select increasing h-indices and increasing g-indices representing the same terms. This gives a convergent subsequence of g, contradiction. Hence the range itself is closed compact and discrete, because each complement of a singleton in the range is closed. It is therefore finite. A value occurring infinitely often gives a constant convergent subsequence, again contradiction. The proof is formalized, rather than substituting the usual first-countable compactness lemma.

**Lemma 2.2 (whole-fiber eventual containment).** If C contains F_y and is stationary at F_y, then every sequence g_n→y eventually satisfies F_{g_n} subset C.

Proof. If not, choose increasing/cofinal indices m_n and points h_n in F_{g_{m_n}} minus C. By Lemma 2.1, a subsequence of h_n converges to x. Continuity and Hausdorffness give f(x)=y. Every term is outside C, contradicting stationarity at F_y, via stationary_iff_hit. This does not require C to be open. The assumption that C contains F_y is essential to the stationarity test used here.

**Theorem 2.3 (saturated inner core).** If C is closed, contains F_y and is stationary at F_y, put

    S(C)=f^-1(T(C))=X minus f^-1(f[X minus C]).

Then S(C) is closed, contains F_y, is contained in C, and is stationary at F_y. Closedness uses openness of the SAME map, not the closed-map theorem: T(C) is the complement of the open image of X minus C. For stationarity, any sequence h_n→x in F_y has images g_n→y. Lemma 2.2 forces its entire image fiber into C eventually, so h_n lies in S(C) eventually. Apply stationary_iff_hit. The core is monotone, idempotent, and preserves arbitrary intersections, simply because full-fiber containment does. In particular this is an INNER saturation rather than the familiar outer saturation f^-1(f[C]), which can add external points.

All of Lemmas 2.1–2.2 and Theorem 2.3, including the closed upper/lower observations, are Lean targets in VietorisFiberRecovery.lean. Their seven-report workflow at 6c898fb06ef976f59e58cdec06ae4403422b2331 passed (see section 8). This is a new use of openness in the ambient stationarity route.

## 3. A weaker countable separation target

**Theorem 3.1.** Suppose there are decreasing closed stationary envelopes C_n at F_y, each containing F_y, and

    for every z != y, there exist n and x in F_z with x not in C_n.

Then F_y has countable weak character in X, even if intersection_n C_n is strictly larger than F_y.

Proof. Set D_n=S(C_n). Theorem 2.3 gives decreasing closed stationary D_n containing F_y. If x is in all D_n and f(x)=z != y, then the entire F_z is contained in every C_n. This contradicts the displayed separation condition. Hence intersection_n D_n=F_y. Apply the previous audited compact_fiber_weak_character_iff to all fibers, once this premise has been obtained for every y.

In particular it suffices to construct pointwise nondecreasing rank assignments r_n on F_y such that

    for every z != y, F_z is NOT contained in
          intersection_n closure(union_{x in F_y} B_{r_n(x)}(x)).

No requirement that the intersection itself contain only F_y. The closed envelopes are stationary at F_y automatically, because each contains a weak neighborhood at each point of F_y. This is the new exact separation objective; necessity is immediate from the old characterization using envelopes intersecting exactly in F_y. The countable selection problem is retained, not eliminated.

The weakening is strict as a condition on a proposed family. For the ordinary projection of the compact square X=[0,1]^2 to its second coordinate, fix y=0 and set

    C_n = ([0,1/2] x [0,1]) union ([0,1] x [0,1/(n+1)]).

Each C_n is closed and contains an ordinary neighborhood of the whole bottom fiber, hence stationary. The intersection contains the entire left half of the square, but no whole fiber at z>0. The inner cores are exactly the horizontal strips [0,1] x [0,1/(n+1)], whose intersection is F_0. This example concerns the new upper-separation operation, not the old common-rank counterexample.

**Stronger selection lemma without compactness (written, Lean target UpperRankRecovery).** For any continuous closed map from a Hausdorff WFC X into Hausdorff Y, if g_n→y with y omitted and h_n are arbitrary lifts (f(h_n)=g_n), then some subsequence of h_n converges to a point of F_y. Indeed their range cannot be closed, or its image would be closed despite omitting y. Extract a converging sequence of its points with limit outside the range by WFC; finite-prefix avoidance and the previous range_lift_subsequence lemma (with the identity map on X) recover a genuine subsequence of h. Continuity puts its limit in F_y. This controls every choice of lifts, not just the existence of some lift.

As a consequence, for ANY single arbitrary rank assignment r on the whole fiber, put R(r)=union_{x in F_y} B_{r(x)}(x), without taking closure. Every g→y eventually has F_{g_n} subset R(r). Otherwise select bad lifts outside R(r); their images omit y since F_y subset R(r). The just-proved arbitrary-selection lemma gives a subsequence converging to x in F_y. It is eventually in B_{r(x)}(x), contradiction. Thus upper rank observations are genuine sequential neighborhoods, not only lower-hit observations. Compactness is unnecessary for this conclusion; openness is needed when passing from closed envelopes to closed saturated inner cores.

## 4. A ZFC construction of adapted fields when actual transport is available

The preceding characterization does not yet provide countably many assignments for an arbitrary open map. Instead of demanding that arbitrary good-center sets are closed, we tested a concrete way to ADAPT the rank fields to the same f.

**Theorem 4.1 (finite reachable window).** Fix y. Suppose some nonempty relatively open window O∩F_y can be transported into finitely many marks H subset F_y in the following sense: for each x in O∩F_y there exists a continuous t_x:X→X with f(t_x(z))=f(z) for all z and t_x(x) in H. The maps may depend on x; their parameter dependence need not be continuous. Then F_y has countable ambient weak character.

Proof. For every g→y, apply the prior audited open_local_range_hit to obtain an actual lift limit in O∩F_y. Transport that convergent sequence by t_x. Its image under f is unchanged, and it converges to a mark in H. Thus H hits every actual lift-limit set in the range convention, and in the subsequence convention after the previously proved tail correction.

Construct closed envelopes directly:
 
    E_n = union_{h in H} closure(B_n(h)),
    C_n = f^-1(f[E_n]).

E_n is closed compact (finite union), and f[E_n] is closed. The C_n are decreasing and contain F_y. Given any z != y, choose an open neighborhood U of F_y disjoint from F_z. Regularity gives a closed neighborhood of each h in H inside U. Choose a rank for each h inside that closed neighborhood, and use their finite maximum. Then E_n avoids F_z. Hence intersection C_n=F_y. If a source sequence converges into F_y, its image sequence converges to y; transport of an actual lift into H provides a hit of f[E_n] for every rank. Thus the original sequence hits C_n, and stationarity_iff_hit gives stationarity. This explicitly recovers the ambient fiber condition, with no assumption of countable relative pseudocharacter of a marked point. One may also derive the same conclusion using the previous finite-transversal theorem. The new input is the actual fiber-preserving transport, not that a finite transversal already exists. All assertions are in ZFC. The finite-window transport and closed stationary envelope construction passed Lean in VietorisFiberRecovery.

For example, if the fibers are orbits of a group acting on X by homeomorphisms, every point in a fiber can be transported to one fixed mark. Orbit quotient maps are open, because saturations of opens are unions of their translates. If the quotient is Hausdorff, compactness makes the map closed. The compact P92 conclusion follows for this class. More generally a relatively open patch of one fiber contained in finitely many orbits of fiber-preserving homeomorphisms suffices; transitivity of the entire fiber is unnecessary. Neither hypothesis is asserted for arbitrary open maps.

**Theorem 4.2 (adapted rank fields, general quotient).** Suppose X is Hausdorff WFC and f is a quotient surjection. For each y choose a_y in F_y. Suppose each x admits a fiber-preserving homeomorphism e_x of X sending a_{f(x)} to x. Define

    B'_n(x) = e_x[B_n(a_{f(x)})].

These are an actual countable weak base of X. They are decreasing, contain x and locally refine open neighborhoods by pulling back through e_x. Each B'_n(x) is a sequential neighborhood of x, since B_n(a) is a sequential neighborhood and e_x is a homeomorphism. Thus the open-set converse follows by pulling back a convergent sequence outside the proposed open, or directly from sequentiality of X. No regularity of x→e_x is needed.

The actual image rank sets are now constant on the fiber:
 
    f[B'_n(x)] = f[B_n(a_{f(x)})].

Hence for each open U of Y, the rank-good centers on F_y are either all F_y or empty. A single sequence of target sets W_n(y)=f[B_n(a_y)] gives the weak-base criterion: forward by openness of f^-1(U); reverse because if W_n(f(x)) subset U then B'_n(x) subset f^-1(U), and the adapted weak-base criterion makes f^-1(U) open, then quotientness makes U open. This is stronger than the earlier Baire-window sufficient criterion in this transport regime: no countable pi-base, compactness, or category regularity of the original rank field is required. It gives WFC of a Hausdorff orbit quotient even without compactness or closedness of the map. Lean targets in AdaptedFiberRanks.lean include the actual adapted weak-base constructor and both directions of the quotient open-set criterion. The general theorem is still conditional on the stated transport hypothesis.

**Failure of automatic homeomorphism extension.** Even for a compact metric open/closed map, a homeomorphism of its fiber need not extend to a fiber-preserving homeomorphism of the source. Let S={0} union {1/n:n>=1}, F=[0,1]. Let K_n contain the grid {i/n:0<=i<=n} and n^2 distinct extra points in (0,1/n^2), chosen outside the grid. Put X=(F x {0}) union all K_n x {1/n} inside F x S. It is closed compact metric, and projection to S is continuous closed and open: at a point of F x {0}, any product neighborhood contains a horizontal interval and a tail of levels, and every sufficiently fine grid hits that interval. At isolated levels openness is immediate. The limit fiber reflection x→1-x cannot extend to a fiber-preserving homeomorphism. Such an extension, continuous at (0,0), would send all n^2 extra points at each sufficiently late level into the portion with first coordinate >3/4 of that same level. This portion has at most n+1 grid points and no extra points, contradicting injectivity. This is a ZFC obstruction to inferring arbitrary fiber-homeomorphism extension merely from the Vietoris structure. It does not refute existence of some usable finite transport window in that example; the compact metric source already gives the P92 conclusion. In particular internal fiber symmetry is not automatically ambient symmetry.

## 5. ZFC adversarial test: hyperspaces, finite-to-countable separation, and a failed disjointization

Let M=[0,1] and X=AD(M) be the Alexandroff duplicate: points (t,1) isolated; basic neighborhoods of (t,0) are (U x {0,1}) minus {(t,1)}, with U open in M containing t. X is compact Hausdorff and first countable. Hausdorff separation follows from disjoint horizontal neighborhoods for distinct coordinates, and the basic deletion separates two copies of the same point. For compactness, any open cover gives finitely many such basic neighborhoods covering M x {0} by compactness of M, leaving at most finitely many upper points to cover separately. First countability uses a countable metric local base of M. Let F=M x {0}, a closed subset.

Any open neighborhood of all F misses only finitely many upper points, by that same finite-subcover argument. A closed stationary C containing F is a neighborhood of every x in F, because in a first-countable space failure of the neighborhood property gives a sequence outside C converging to x. Thus it contains an open neighborhood of F, and misses only finitely many upper points. For each finite set of upper points there is a clopen stationary envelope excluding them (delete their finite union of closed isolated singletons). However any countable family of stationary envelopes misses at most countably many upper points in total. Its intersection cannot equal F. This is an actual ZFC failure of the pointwise/finite compact separation→countable ambient weak-character step for a closed subset, even in a compact first-countable source. It does NOT realize F as a bad open-map fiber.

Now use the actual Vietoris hyperspace K(X) of nonempty compact subsets. Consider

    K_family = {F} union {F union {(t,1)} : t in M}.

Each added member is isolated in this subspace by the lower-hit test on the corresponding upper singleton. Every basic Vietoris neighborhood of F contains all but finitely many added members: lower-hit observations true of F stay true on supersets, and any open upper bound containing F omits only finitely many upper points. Conversely each finite deletion can be realized by an upper test on the complement of those points. Hence K_family is the one-point compactification of the uncountable discrete set M. It is compact, and closed in K(X) since the latter is Hausdorff for compact Hausdorff X (separate distinct compact sets using a point of one outside the other and disjoint open neighborhoods of that point and the other compact set). K_family is not WFC. At its nonisolated point each member of a countable weak base would be a sequential neighborhood and so contain all but finitely many isolated points (otherwise a sequence of distinct missing points converges to the nonisolated point). The intersection of countably many such sets contains isolated points, contradicting the local cofinality of a weak base. By closed heredity, K(X) is not WFC.

This directly refutes the proposed hyperspace inheritance step in ZFC, with a compact FIRST-countable source. The failure is that K_family overlaps at F and is not a partition.

Try to repair the overlap by taking the tagged incidence space

    E = {(K,x) in K_family x X : x in K}.

It is closed in the compact Hausdorff product: for x outside K, choose disjoint opens separating x and the compact K, and use the upper test for K. Projection E→K_family is continuous surjective and closed. It is open because the image of the intersection of a product basic open V x U with E is exactly V intersect the lower-hit test H(U). Thus the fibers really are disjoint, and this is a genuine continuous open/closed compact map onto a non-WFC target. But the source FAILS the required WFC premise: choose any x in F. The closed slice K_family x {x} lies in E and is homeomorphic to K_family. This refutes the naive disjointization as a P92 counterexample. It illustrates the more general obstruction that a closed non-WFC subspace of the target admitting a continuous section into a Hausdorff source forbids WFC of the source (the compact image of the section is closed). No actual counterexample with all original hypotheses has been obtained.

The AD examples and the graph construction are written proofs; not claimed formalized in Lean. They test exactly the local-to-global and partition steps, not previous finite-transversal controls.

## 6. What the catalogue supplied, and what it did not

Real runs, not inferred outputs:

- [Scoped detector and first catalogue run 49014184267](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49014184267/job/150760289527), exact source SHA be17f9c29ab2b49964952dec4605c4a9e45be40a, separate pinned detector checkout 4be300d2da129fbe94db4cf3f7caf4461adc18f9. Executed the three requested commands and four specified Mathlib searches, plus two exact map/compactness searches. Full original artifact 16634055849; extracted actual structured outputs [compositional](P92-VietorisCompositionalTrace.json), [finite incidence](P92-local-global-trace.json), and [catalogue hits](P92-VietorisCatalogueTrace.txt) are preserved in this branch.
- [Precise sublemma re-query 49015309978](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49015309978/job/150763916402) searched SeqCompactSpace.tendsto_subseq, closure preimage identity, Lindelof countable subfamily and open_local_range_hit. This does not replay the 100 old queries.
- Normal reader returned open-premises, finite-boundary and one-point lifting candidates. In the compact question T1(Y) and Hausdorff(X) are satisfied by the original conventions, but finite boundary / fixed one-point lifting are not established. No successful general chain. It also returned the existing finite incidence control, not counted as new mathematics.
- Project statement and kernel_replayed_local searches correctly recovered the existing ambient fiber weak-character equivalence and explicitly indexed its missing premise. No new closure from those records.
- Mathlib proper-map characterization is applicable to the same f because continuous, closed, compact fibers; it supplies no countability. Scalar semicontinuity results require a linearly ordered target, so cannot be applied to K(X). Compact-open function-space results are lexical matches, not Vietoris bridges.
- Exact IsOpenMap.preimage_closure_eq_closure_preimage (Maps/Basic.lean L409) uses the actual continuous open f and gives closure of a saturated preimage. Its neighboring interior/frontier identities likewise use the same f. The upper-containment closedness and inner saturation proof above were derived explicitly, not asserted to follow from a theorem about hyperspaces.
- IsCompact.elim_finite_subfamily_closed (Compactness/Compact.lean L255) is applicable on each compact external test set. IsLindelof.elim_countable_subfamily_closed (Compactness/Lindelof.lean L215) would give the desired countable selection on the entire complement, but that subspace has not been proved Lindelof; applying it to X would also be wrong because F_y remains in the intersection. The AD example demonstrates the precise obstruction.
- SeqCompactSpace.tendsto_subseq (Sequences.lean L249) is applicable only AFTER establishing sequential compactness by Lemma 2.1. The neighboring CompactSpace.tendsto_subseq assumes ordinary first countability and cannot be used in P92. This is an actual bridge in the new Lean proof.
- IsMeagre.preimage_of_isOpenMap (Baire/BaireMeasurable.lean L167) transfers a meager subset of Y to X under the actual continuous open f, not the arbitrary rank field on one fiber. Thus it cannot supply Baire regularity of the good-center sets. The adapted field in Theorem 4.2 avoids that missing premise by genuine transport.
- The previously certified open_local_range_hit is actually applicable to the open window of Theorem 4.1, since compact Hausdorff X is regular and the window meets F_y. This is used in its Lean proof. The subsequent transport is new, not found by a lexical match.

Opened pinned Mathlib source for the exact named map, compactness, Lindelof, proper, semicontinuity, category and sequence lemmas. All links in the trace point to mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b; no substitution of first countability for WFC.

New finite local-to-global packet [P92-local-global.json](P92-local-global.json) was passed through the normal BridgeProIntake.mjs command with bridge-incidence.v1. Six local rows each have a separate essential label; exact minimum 6 (actual, per-step and consistent-within-row). This witnesses growth of the number of retained labels in the supplied finite table, not impossibility of countable selection in topology. Finite conjunctions of rank envelopes are of course possible by maxima; the packet is not a representation of all topological combinations. The real AD construction in section 5 proves failure of the unrestricted local-to-countable implication. No tool contract or CLI was changed.

## 7. Current scope and exact next lemma

P92 compact remains OPEN in ZFC in this research. The conditional PFA answer and the old relative-mark/countable-fiber theorem remain untouched. The new upper-core/one-point-per-fiber criterion reduces the countable separation task, and the transport theorem gives a genuine map-specific positive class in ZFC. Neither proves arbitrary compact open maps have the needed sequence of envelopes.

First next lemma: For an actual compact open partition, find countably many closed rank envelopes at F_y whose intersection contains no other complete fiber. Attempt to construct an ambient transport/selection on a relatively open window, or a countable family of closed stationary tests missing at least one point of each external fiber. If pursuing disjointization, it must avoid the closed-section obstruction demonstrated above and verify WFC of the entire incidence domain, not just its individual fibers. Baire regularity of arbitrary rank choices remains unjustified. No PFA substitution for ZFC. General P92 has the new arbitrary selection and orbit-quotient subcase but no full result.

## 8. Audit evidence so far

VietorisFiberRecovery.lean: exact SHA 6c898fb06ef976f59e58cdec06ae4403422b2331, [run 49015088986](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49015088986/job/150763190329), all 7 named reports pass under the pinned Lean/mathlib, warnings as errors, and only propext, Classical.choice, Quot.sound. Initial run 49014803272 failed elaboration/lint in the transport construction; corrected without weakening statements. UpperRankRecovery and AdaptedFiberRanks audit statuses will be recorded on their actual checked SHAs. All written counterexamples, exact Vietoris embedding and group-action corollary are written proofs, not represented as entirely Lean formalized.


### Completed exact audits

All 14 new named declarations passed, using pinned Lean/mathlib and warnings as errors. The allowlist is exactly the ordinary propext, Classical.choice, Quot.sound; no sorryAx, no extra assumptions inserted as axioms. Each source blob was checked unchanged at the present documentation checkpoint.

| Module | Exact source SHA | Source blob | Reports | Exact run |
|---|---|---|---:|---|
| VietorisFiberRecovery | `6c898fb06ef976f59e58cdec06ae4403422b2331` | `1ad51c014f23260196772fca048731c97b14987f` | 7 | [49015088986](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49015088986/job/150763190329) |
| UpperRankRecovery | `188038b66646a9a933d20039186fe1871da77c71` | `cd2cca24506ace0f871586ed96628ed6ddff8de4` | 4 | [49015555164](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49015555164/job/150764712008) |
| AdaptedFiberRanks | `0ea833382d5ba67454fedaa6996700eb6ecbff40` | `01ae9daed80a4af69cf374959f26e01ab54553f2` | 3 | [49015624717](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49015624717/job/150764929677) |

VietorisFiberRecovery verifies both subbasic observations, compact WFC sequential compactness, upper eventual stationarity, saturated stationary cores, finite-window lifting and the entire conditional stationary-envelope construction. UpperRankRecovery verifies arbitrary closed-map lift extraction without compactness, upper actual rank containment, the one-excluded-point-per-fiber criterion, and its closed rank-envelope version. AdaptedFiberRanks verifies a genuine transported countable weak base, constancy of actual rank images on a fiber, and the full quotient weak-base theorem under the explicit fiber-preserving homeomorphism hypothesis. Earlier failed runs 49014803272 and 49015309920 had ordinary elaboration and lint errors, corrected without weakening the mathematical hypotheses or audit. The written topology counterexamples, group-action corollary, and the converse of the new separation formulation (immediate by the earlier theorem) are not claimed fully formalized. No new full original-scope closure; the general existence of the countable family remains missing.
