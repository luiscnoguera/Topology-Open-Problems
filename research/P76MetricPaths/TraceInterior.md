# P76: recover the Scott interior on the clopen information trace

Luis Noguera — mathematical proof, Lean candidate pending replay.
Base ab1edf0e19ef8e2814c151dd4bc42fa7176fd11d, verified initial branch head.
Scope: Chapter 3, Problem 16(1), p.20, fixed Z and individual Y. Use DirectObservation.md (constant-clopen test and its exact discrete-target converse) as a lemma, not as the new proof. No numbered closure.

## 1. Information code and the closed trace

Let B be the image of the continuous evaluation map q:Y→2^{Clop(Y)}, q(y)=(1_C(y))_C, with the subspace topology of the product of discrete two-point spaces. No closedness, openness, quotient-map property, injectivity or perfectness of q is assumed. Every clopen of Y is the inverse image of a coordinate clopen; conversely pullbacks of clopens are clopen. Fix a compact A⊆Y, put L=q[A] and S=q^{-1}L. L is compact closed in the Hausdorff B, S closed in Y. Moreover

    S = intersection {C clopen in Y : A⊆C}.                (1)

Indeed if q(x)∉L, use the clopen base of B and compactness of L to choose a clopen neighbourhood of L missing q(x), then pull it back. Alternatively for each a∈A choose a clopen containing a but not x and take a finite union. The hull in (1) is closed for any A; compactness of A is needed to identify it with the inverse image of its image rather than the inverse image of the closure of its image. The trace S retains the original subspace topology, not the coded topology. A and L are fixed throughout the reconstruction.

## 2. Trace-interior reconstruction lemma (the new finite recomposition)

Fix a compact family H of opens of Y. Define

    P_A = {V open : V∩C∈H for EVERY clopen C⊇A},
    J_A = int_Scott(P_A).

Do not suppose P_A Scott-open. The interior is the union of all compact families contained in P_A. This changes the object carrying the test, not its definition.

**Lemma.** For every A (even noncompact, using its clopen hull S), and opens V,G in Y,

    V∈J_A and V∩S⊆G  ==>  G∈J_A.                          (2)

Proof. Cover V by G and the clopen sets disjoint from A which cover V\G, using (1) in its hull form. Scott openness and upward closure of J_A yield a finite selection of this cover whose union belongs to J_A. Write D for the union of the selected clopens other than G, allowing D=∅. Thus D is clopen, D∩A=∅ and G∪D∈J_A.

Let J'={R open : R∪D∈J_A}. This is Scott-open, since union with a fixed open preserves inclusion and nonempty directed unions. It contains G. For each R∈J' and each clopen C⊇A, the single mask C\D is clopen and contains A. Since R∪D∈J_A⊆P_A,

    (R∪D)∩(C\D) = R∩(C\D) ∈ H.

By upward closure R∩C∈H. This works for all C with the SAME finite D. Hence J'⊆P_A, so J'⊆J_A and G∈J_A. No compactness of S or closure of q is used. This is finite recomposition of the discarded pieces, not CE (no local compact carriers for those pieces are constructed).

**Trace family.** For the subspace S let T be the family of relative opens which are traces of members of J_A. By (2), membership of an ambient open G in J_A is equivalent to membership of G∩S in T. T is Scott-open: upward closure follows by lifting a relative open to an ambient open and applying (2). For a family of relative opens whose union belongs to T, choose an ambient open lift of each, take their union, use (2) to deduce this union lies in J_A, and select finitely many by Scott openness. Their traces have union in T. This argument includes the empty family, with empty union; it does not require a continuous choice of lifts. Equivalently one can use the largest open extension (Y\S)∪O, which preserves nonempty directed unions, since S is closed.

**Recovery.** If U∈J_A and S is consonant, apply consonance of S to T at U∩S. It gives a compact K⊆U∩S such that all relative open neighbourhoods of K belong to T. The inclusion S→Y is continuous, so K is compact in Y. For any ambient open G⊇K, its trace is in T, whence G∈J_A⊆P_A⊆H (use C=Y). This is the exact original generator, including every open G containing K. No need to control V∩C⊆G as a set or to assume any neighbourhood of a point is compact.

In particular, it suffices to find an A with U∈J_A, not to make the full family P_A Scott-open.

## 3. Independent activation: joint Scott intersection

Use the following familiar topological property, stated explicitly to avoid relying on variants of infraconsonance:

    (M) The intersection map O(Y)_Scott × O(Y)_Scott → O(Y)_Scott
        is jointly continuous at (U,Y) for every open U.

Full joint Scott continuity of intersection suffices. Also Scott topology commuting with the binary ordered-lattice product suffices: intersection is monotone and preserves directed joins on the ordered product (a shared index dominates the two indices for each point), hence Scott-continuous there. No regularity is used. Literature: Jordan–Mynard, Core compactness and diagonality in spaces of open sets (journal page https://polipapers.upv.es/index.php/AGT/article/view/1648); Dolecki–Mynard, When is the Isbell topology a group topology? (https://arxiv.org/abs/1002.2886). We explicitly require (M), not merely separate Scott continuity or an unqualified equivalence with infraconsonance in every separation class.

Let H,U be the original test. By (M) choose compact families J0,M0 with U∈J0, Y∈M0, and V∩O∈H whenever V∈J0 and O∈M0.

For Z=discrete 2 and C_2(Y), apply the previous constant-clopen criterion to M0 at Y. It supplies one compact A such that every clopen C⊇A belongs to M0. Hence J0⊆P_A, so U∈J_A. In general for fixed nonindiscrete Z use the necessary direction of the same constant-clopen test from C_Z(Y). This uses Z-consonance only once to obtain A, before the trace construction. We do NOT assert U∈J_A for every possible previous observation A.

Define another structural property, independent of H:

    (T) For each compact A⊆Y, the subspace q^{-1}(q[A])
        with its original topology is consonant.

This is consonance of the compact-label traces, not their compactness or local compactness. It may be verified by standard sufficient criteria for consonance of the traces. It is also equivalent to existence, for every compact A, of a compact L'⊆B containing q[A] with q^{-1}L' consonant: the smaller trace is closed in the larger, and closed subspaces of consonant spaces are consonant (proof below). This permits a cofinal collection of compact labels.

**Exact decomposition.** For every space Y and every fixed nonindiscrete Z,

    C(Y) iff [C_Z(Y) AND (M) AND (T)].                    (3)

Sufficiency: activate the interior by (M) and C_Z(Y), use (T) and section 2 to recover K inside the original U. Necessity: C(Y) implies C_Z(Y) by consonance_all_targets. It implies even global joint Scott continuity of intersection: at V∩W∈H choose compact K⊆V∩W generating H, then both factors can use the Scott-open family of opens containing K. It implies (T) because consonance is closed-hereditary without separation hypotheses. To prove the latter, let S closed in Y, H_S compact on S, and O∈H_S. Lift H_S by restriction of ambient opens, which preserves unions and inclusion. Choose ambient U with trace O; consonance of Y gives K⊆U compact generating the lifted test. K∩S is compact, contained in O. For any relative open G containing K∩S, take ambient open G' with trace G and add Y\S. This contains K and still has trace G, so G∈H_S.

Under the antecedent C_Z(Y), ordinary consonance is therefore equivalent to two separately stated structural conditions (M)+(T). This is a sufficient domain condition and an exact conditional factorization, not a classification of either property by simpler invariants and not a necessary condition for the vacuous material implication when C_Z(Y) fails.

A more precise mask-only form replaces (M) and C_Z by joint continuity at (U,Y) of

    O(Y)_Scott × Clop(Y)_k → O(Y)_Scott, (V,C)↦V∩C,

where Clop(Y)_k is identified with C_k(Y,2) via characteristic functions. At Y the neighbourhood basis is exactly {C clopen:A⊆C} for compact A: negative tests at the constant 1 are vacuous. Thus this mixed continuity is equivalent to existence of a compact A with U∈J_A for each H,U. It follows from (M)+C_2 (or C_Z for nonindiscrete Z) by the preceding construction. Conversely it implies C_2 by the exact constant-clopen criterion, and with (T) implies C(Y). Necessity of mixed continuity follows from a compact generator at V∩C, in particular at (U,Y). This gives the sharper exact two-obligation factorization C(Y) iff mixed continuity at (U,Y) for all U AND (T), without any target hypothesis. For an indiscrete Z (including empty), C_Z(Y) is automatic, so it cannot activate the mask step; the fixed-target implication then is C(Y) itself. For general nonindiscrete Z this is a sufficient route using just its binary masks, not a claim that all its observations factor through q.

### 3.1 Initial topology of compact-code traces: an exact structural equivalence

For each compact A let r_A:O(Y)→O(S_A) be the trace restriction. It is Scott-continuous because it preserves arbitrary unions and inclusion. Let tau_tr be the initial topology on O(Y) induced by all r_A into their Scott spaces. Then tau_tr⊆sigma_Y, with no assumption on Y.

**Proposition.** The following are equivalent:

(i) mixed masking continuity at all (U,Y);
(ii) for each H,U∈H there is compact A with U∈J_A;
(iii) tau_tr=sigma_Y.

The equivalence of (i) and (ii) was proved above from the neighbourhood basis of Clop(Y)_k at Y. For (ii)⇒(iii), J_A is a trace pullback of a Scott-open family on S_A by §2, contains U, and lies in H. For (iii)⇒(ii), choose a finite intersection of inverse images of Scott-open trace families containing U and contained in H. If their compact labels are A_1,...,A_n, use A=union_i A_i (the empty union is allowed). Each S_{A_i}⊆S_A, since S_A=q^{-1}q[A]=union_i S_{A_i}; restrictions O(S_A)→O(S_{A_i}) are Scott-continuous. The finite intersection thus equals the pullback J of one Scott-open family on S_A. It contains U and is contained in H. Because every mask C⊇A contains S_A, membership in J survives intersection with C. Hence J⊆P_A and U∈J_A.

This also identifies J_A as the LARGEST Scott-open family contained in H which is saturated under restriction to S_A. Indeed any such J⊆H satisfies J⊆P_A by trace equality after masking, hence J⊆J_A. The reverse is section 2. No compact generator was used in proving the equivalences (i)-(iii).

Consequently the exact decomposition C(Y) iff (tau_tr=sigma_Y) AND (T) expresses the obstruction in terms of an initial topology of independently defined restriction maps and consonance on the original closed traces. Under C_Z, (M) supplies the first factor. This is not a definition of a recoverable trace in terms of the desired K. The first factor is a compatibility property of an inverse system of open-set lattices, while the second concerns ordinary topology on its closed subspaces.

### 3.2 Return to the fixed general target: replace the binary mask algebra

The finite-removal argument actually works for a family F_A of open masks containing A, provided:

* Y∈F_A and F_A is downward directed under inclusion;
* for every x outside S_A=intersection F_A, there is an open neighbourhood E of x and a member C∈F_A disjoint from E.

These are elementary independent conditions on masks; the second implies S_A closed. The clopen masks have both. For a finite selection of off-trace neighbourhoods E_i, each has an avoiding mask C_i. The union D of the E_i need not be closed or clopen. Given any mask C, choose a SINGLE smaller mask C' contained in C∩C_1∩...∩C_n by directedness. Then (R∪D)∩C'=R∩C'⊆R∩C. This replaces the C\D identity in §2. The rest (translation of Scott families, trace saturation, trace family, compact generator) is identical. In particular (M) activates the interior whenever C_Z supplies A and F_A consists of preimages under maps equal to p on A for the fixed target open D.

There is a concrete target-dependent construction, not defined by recoverability. Fix p∈D⊆Z open with some r∉D. Suppose Z has continuous maps mu:Z×Z→Z and eta:Z→Z satisfying

    mu(p,p)=p, mu^{-1}(D)⊆D×D,
    eta(p)=p, closure_Z(eta^{-1}D)⊆D.

For each compact A⊆Y take ALL masks

    F_A={g^{-1}(D): g:Y→Z continuous, g|A=p}.

The constant p gives Y. For two such masks use mu(g,h) to get a common refinement. For a mask g^{-1}D, the mask (eta∘g)^{-1}D has closure in g^{-1}D: continuity implies closure_Y(g^{-1}(eta^{-1}D))⊆g^{-1}(closure_Z(eta^{-1}D)). Therefore each outside point of the intersection has an open neighbourhood disjoint from a mask. Write S^Z_A for this closed hull, which retains all the inner topology of the points that the target cannot remove.

The constant_observation lemma of DirectObservation, applied to M0 at Y, supplies a compact A such that ALL F_A lie in M0. Therefore the same activation by (M), interior reconstruction, and closed-heredity argument prove the exact target-sensitive decomposition

    C(Y) iff C_Z(Y) AND (M) AND
         [for every compact A⊆Y, S^Z_A is consonant].

Both directions hold without any separation premise on Y. This is sufficient for the P76 implication under the two structural domain factors. For Z without these operations, the binary subfamily of masks (p on a clopen, r off it) is still available for every nonindiscrete Z, giving (3).

Examples of gates: Z=discrete 2 with p=1,D={1}, mu=min and eta=id; Z=R with p=1,D=(1/2,∞), mu=min, eta(t)=2t−1; Z=[0,1] with D=(1/2,1], mu=min and eta(t)=max(0,2t−1). In the last two examples the hull is A on a completely regular Hausdorff Y (a compact A is closed and every outside point can be separated by a continuous scalar equal to 1 on A and 0 at the point). Since every binary mask also belongs to F_A, S^Z_A⊆S^2_A, so the new trace criterion can be strictly easier than the binary one: on the known connected dissonant metrizable spine, a singleton has S^R_A=A but S^2_A=Y. This is a control for information loss, not a claim that the spine satisfies M or C_R. The classical real-target theorem is stronger on completely regular domains and remains the preferred proof there.

The general mask-family lemma and these gates are written proofs in this session, not claimed formalized by the clopen candidate.

## 4. Dual obstruction: what can and cannot be directed

Suppose H,U has no compact generator and C_Z(Y) holds. Let B_U consist of bad opens contained in U. Each compact K⊆U lies in a member of B_U (intersect a bad open containing K with U). B_U is lower and closed under directed unions. It cannot be directed, nor can it contain a directed subfamily cofinal for all compact tests: the singleton tests imply the union is U, so directed closure would make U bad. This pinpoints the false inference in trying to direct all original failures.

The corrected dual object is mask saturation

    B^A = {V open : for SOME clopen C⊇A, V∩C∉H}.

It is lower and contains the original bad opens. Its Scott closure has complement J_A, exactly the interior construction of section 2. That complement is trace-saturated by (2); thus the closed hull of mask-saturated failures is also trace-saturated. This is a genuine directed closure of failures with the appropriate equivalence imposed, not a directed subfamily absorbing all compacts of U. For any A activated by (M), U∉cl_Scott B^A. Its closed bad trace family in O(S) is the complement of T. For every compact K⊆U∩S, choose an ambient bad G⊇K. Since P_A⊆H, G∉J_A, hence G∩S is a bad trace containing K. Thus a dissonant U produces a single dissonant trace U∩S. Under (T) this is impossible. This is the contrapositive of the reconstruction lemma; do not count it as an independent third solution.

The single fixed Isbell test used to choose A is the previous constant-clopen test at M0,Y, with fixed target open D separating p,r. No varying H, anchor or target open is used for different observations. Without (M) we cannot guarantee that this A has U in J_A, even when C_Z holds; a failure of joint masking continuity involves variable V as well as C, and does not itself contradict continuity of Isbell tests on C(Y,Z). This is the first remaining independent obstruction.

Concrete diagnostic: take the compact convergent sequence Y={0}∪{1/n:n≥1}, A={0}, H={opens meeting Y\{0}} and U=Y\{0}. Every clopen containing A meets U, so U∈P_A. But U is the increasing union of its finite initial segments, each failing P_A by choosing its clopen complement as mask. Thus U∉J_A, even though Y is compact Hausdorff and consonant. The missing step is precisely the passage from separate masking to a jointly stable neighbourhood, not a failure of consonance. Choosing A through (M), rather than reusing an arbitrary admissible A, is essential.

## 5. Controls and scope

Clopen-base domains: S is the saturation of A for the original topology, hence compact (any open cover of S covers A, and a finite union covering A covers S). So (T) is automatic, even non-T0. The earlier clopen detector yields C(Y) under C_Z(Y), hence (M). Locally compact domains and the earlier perfect-cut, label-first and CE results yield (M)+(T) whenever their hypotheses and C_Z(Y) hold, by necessity in (3). We are not claiming that (M)+(T) follows unconditionally from each earlier domain premise without the target antecedent.

Noncircularity of (M)+(T) without C_Z: Francis Jordan constructed a completely regular countable infraconsonant nonconsonant space with exactly one nonisolated point (Topology Appl. 158 (2011), 1695–1698, https://doi.org/10.1016/j.topol.2011.05.035). Such a T1 prime space has a clopen basis, hence (T) holds by compact saturation; (M) follows from the known equivalence of infraconsonance with joint Scott intersection for completely regular spaces (Jordan–Mynard, Core compactness and diagonality, Theorem 3.1 in the published paper). Thus (M)+(T) do not imply C(Y) by themselves. The new factorization correctly excludes C_2(Y) here. This is a published control, not a new example or a new proof of the earlier clopen theorem.

Strict non-CE control with a nontrivial code: Y=Cantor×ell^2 (real infinite-dimensional Hilbert space). It is completely metrizable, hence consonant by the classical Dolecki–Greco–Lechicki theorem. Its clopens are pulled back from Cantor because each Hilbert fibre is connected, so the code image identifies with Cantor and each compact-label trace is L×ell^2, complete metrizable. Thus (T) also follows directly. The code is not perfect (noncompact fibres) and not closed (take a sequence of distinct labels b_n→b and the closed set {(b_n,n e_1):n≥1}, whose label image misses its limit). (M) follows from the known consonance, not a new proof of completeness. CE fails at every point: a singleton A forces every mask to include its whole Hilbert fibre, and CE would force a relative open neighbourhood of the point inside a compact K intersected with that closed fibre, impossible in infinite-dimensional Hilbert space. This verifies the exact decomposition does not exclude consonant domains outside CE, but is not a novel claim that this known completely metrizable domain is consonant.

The original P76 is resolved under (M)+(T) for a nonindiscrete fixed Z, with an exact factorization of the conclusion under C_Z(Y). It remains open how to infer (M), or the sharper mixed continuity, from C_Z(Y) together with simpler conditions on the traces, or to replace (T) by tractable invariants for general nonconsonant fibres. A connected domain has S=Y for nonempty A; no binary coding can prove its consonance without additional information about Y. Do not present (3) as a solution of the unrestricted problem.

## 6. Verification

The initial DirectObservation audit (run 49076707220) failed at an ambiguous indicator (Set.indicator vs FunctionCertificates.indicator). The qualified-name repair in 3145d0a6672b462cf54e2bf505883cd83c6f0481 passed all 15 named axiom reports (run 49077544369, job 150964910195).

The initial TraceInterior audit (run 49077992349) failed on two subtype membership casts. Both casts were repaired and the two discovered mask-difference lemmas integrated in 92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0. **Final source audit: [run 49078370376](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49078370376), replay job 150967523794, success.** Lean compiled without the detector, checking all 15 DirectObservation and 12 TraceInterior named reports against the standard axiom allowlist (propext, Classical.choice, Quot.sound). In particular core_trace, traceFamily_compact, trace_recover, trace_activation and trace_detector passed. trace_exact depends on no axioms. No sorryAx appears in these final replay reports.

Detector job 150967524056, same run: pinned independent detector checkout 16f177aeb6c95e46960547de080a3ec3c0bcb098, bridge_discover via --frontier-report. Discovered IsClosed.sdiff and IsOpen.sdiff; both explicit terms independently recompiled without the finder. The third probe, (R ∪ D) ∩ (C \\ D) ⊆ R ∩ C, returned frontier abstained (budget=false; detector exit 1). The integrated proof handles this inclusion directly. The successful detector job verifies the two extracted terms, not a successful search for all three goals.

Scope: the certified module implements the clopen hull, Scott interior, finite removal, induced trace family and compact recovery, and the implication/equivalence under explicit MeetTop and TraceConsonant hypotheses. The binary-cube identification, necessity of the closed-trace condition, initial-topology characterization, target-dependent directed-mask generalization and examples are written mathematical proofs, not separately Lean-certified in this round. Local environment lacks Lean/Lake and direct Git DNS; compilation and discovery executed in the branch-specific GitHub Actions jobs. No unrestricted P76 closure; main and counter untouched.


## Subsequent resolution of the pending selection implication

The proposed implication C_2(Y)+(T) ⇒ tau_tr=sigma_Y is **false**, even for completely regular Hausdorff Y with all compact-code traces compact. See [TraceCounterexample.md](TraceCounterexample.md) for the full ZFC construction and the fixed test whose Scott core fails for every compact A. The certified conditional reconstruction above remains valid; do not remove MeetTop by asserting this disproved implication. No general P76 closure.
