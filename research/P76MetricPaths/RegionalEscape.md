# P76 — regional escape and joint Scott activation

Luis Noguera. Starting checkpoint 5206ffa6d7987372932791642653052e184ddf57; initial research branch head verified equal.
Use the certified core TraceInterior.lean at 92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0 (audit 49078370376). The negative two-layer result in TraceCounterexample.lean at f3482d6df8e8941cf3345db1d30aaf26592671ba has now been verified: run 49080124471, replay job 150973008196, success, all 16 requested axiom reports allowed, no sorryAx. The interval version remains a written proof. Do not attempt the refuted C_2+(T) implication again.

Book scope: Open Problems in Topology II, Chapter 3, Problem 16(1), printed p.20 (draft marginal 75), asks for conditions on the individual domain Y for a given target Z such that Z-consonance implies consonance. See the previously checked page and statement in DirectObservation.md/TraceInterior.md. This paper gives a new sufficient structural condition, not a general closure of P76.

## 1. What must be closed, and where

Let q:Y→B be the canonical clopen evaluation into its image in 2^{Clop(Y)}. B is Hausdorff with a clopen base; q is continuous and all clopens of Y are pullbacks of clopens of B. For compact A⊆Y, L=q[A] is compact and S=Hull(A)=q^{-1}L is closed. Use the original topology on S.

Fix ONE closed region F⊆Y. No global closed-map premise is made.

(E1) For each closed D⊆F with D∩S=∅, L∩cl_B q[D]=∅.

This is exactly the assertion that q|F has no closed-set escape at L, for closed sets avoiding the trace. It need not be closed at other labels or on other regions. It is equivalent to existence for each such D of a clopen C⊇A with C∩D=∅. In the forward direction take a clopen neighbourhood N of compact L inside B\cl_B q[D] and pull back; in the reverse direction C=q^{-1}N for a clopen N and q[D]⊆B\N.

In particular, for an open W with cl_Y W⊆F and an open G with cl_Y W∩S⊆G, the closed region D=cl_Y W\G satisfies E1. The same mask gives W∩C⊆G. This is the regional form of closed_trace_recovers. It does not assert that cl_Y W∩S is compact.

The missing Scott step requires controlling masks simultaneously, rather than applying E1 independently to each failed choice. Define

(Eω) For every sequence D_n of closed subsets of F disjoint from S,
          L∩cl_B(⋃_n q[D_n])=∅.

For compact A this is equivalent to one clopen R⊇A avoiding ALL D_n. This is what the Lean definition Escape F A expresses (with Hull A); the displayed projection condition is its geometric interpretation.

**Exact split.** Eω iff E1 and
(E2) for every sequence of clopens C_n⊇A there is a clopen R⊇A with F∩R⊆⋂_n C_n.

Indeed Eω gives E1 by constant sequences; apply it to F\C_n (closed subsets of F disjoint from S) to obtain E2. Conversely use E1 to get C_n avoiding D_n, then E2 to refine them on F. Eω is also equivalent to E1 plus S∩F being a P-set in F: every countable intersection of relative open neighbourhoods of S∩F contains a relative open neighbourhood of it. For this converse, the closure in F of the union of D_n misses S, and is closed in Y, so E1 applies to that single closure. The forward direction uses D_n=F\O_n for relative open O_n containing the trace. Empty regions and empty anchors cause no exception.

Thus E2 is **regional countable mask compatibility**, not an assumption of a P-space base. Even for a non-P-space B, the compact anchors may be enlarged to suitable compact label sets. No blanket statement about all intersections of base opens is used.

## 2. The countable regional thinning lemma

Fix the original Scott-open H and its test U. Fix a closed F, an anchor A with Eω on F, and a robust open W∈P_A with cl W⊆F. Suppose E_n are open and cover cl W∩S. Let R_n=union_{j<n} E_j.

Claim: some W∩R_n belongs to P_A.

If not, choose for each n a clopen C_n⊇A with W∩R_n∩C_n∉H. The closed sets

    D_0 = cl W \ ⋃ E_n,
    D_{n+1} = F \ C_n

all lie in F and avoid S. Apply Eω to obtain a SINGLE clopen C⊇A disjoint from all of them. Then W∩C⊆⋃ E_n and W∩C⊆C_n for every n. Since W∈P_A,

    W∩C = ⋃_n (W∩R_n∩C) ∈ H.

The family on the right is increasing, so Scott openness yields n with W∩R_n∩C∈H. Upward closure gives W∩R_n∩C_n∈H, contradiction.

This is the countable thinning mechanism from LabelFirst, with simultaneous local escape replacing the global P-space axiom. In contrast to LabelFirst, it makes no compactness assumption on the closures of the selected pieces. The output is a robust open, not a compact carrier.

## 3. The new joint Scott neighbourhood

Assume additionally F∩S is Lindelöf (in its original topology) and that near each point x of F∩S, for every ambient open G containing x there is an ambient open E containing x with cl(E∩F)⊆G. The latter is automatic if Y is regular, or if F is regular at these points. No separation axiom on all of Y is needed for this local lemma.

Define, with the SAME F and A throughout,

    J = {G open : ∃ W∈P_A with cl W⊆F and cl W⊆G}.

This is an actual constructed Scott family, not a hypothesis of stability.

**Theorem.** J is Scott-open and J⊆P_A.

Upward closure is immediate, and J⊆P_A by upward closure of H and W⊆G. For Scott inaccessibility let a union of ambient opens G_i belong to J, with witness W. The closed subset cl W∩S of the Lindelöf F∩S is Lindelöf. At every point of cl W∩S choose G_i containing it and an ambient open E with cl(E∩F)⊆G_i by the local shrinking premise. Select a countable subcover E_n of that trace, with corresponding G_{i(n)}; finite covers can be padded by the empty set (if the original family is empty, the same proof uses only empty pieces).

Apply the regional thinning lemma: for some n, W'=W∩(union_{j<n} E_j)∈P_A. Now cl W'⊆F, and the closure of a finite union is the union of its closures, so

    cl W' ⊆ union_{j<n} cl(E_j∩F) ⊆ union_{j<n} G_{i(j)}.

Discard padded empty pieces. The finite union of the selected original opens belongs to J with witness W'. This proves precisely the finite-union formulation of Scott openness, including the empty family case.

Thus if the original U contains cl W for any robust W as above, U∈J⊆P_A and U∈Core(H,A). Apply the CERTIFIED trace_recover with consonance of Hull A; do not reprove recovery. It returns a compact K⊆U generating H at U, i.e. every ambient open G containing K is in H.

**Finite case.** If F∩S is compact, replace the countable cover by a finite cover and use only E1: choose a clopen C⊇A avoiding D=cl W\union E_j. The single open W'=W∩union E_j is robust, since for every mask N⊇A, W∩C∩N belongs to H and is contained in W'∩N. The finite closure bound above yields the same J. This isolates exactly what ordinary local closedness provides in the compact-trace case. For noncompact Lindelöf traces the simultaneous step, not the final certified recovery, is the extra ingredient.

## 4. Choose the compact jointly with the test

For a regular Y (without any Hausdorff axiom), impose the geometric cofinal-anchor condition

(RCE) For each closed F⊆Y and each compact A0⊆Y there is a compact A⊇A0
      such that Eω holds for F,A and F∩Hull A is Lindelöf.

One may instead require it for a chosen family of closed regions F with the property that every open U is covered by interiors of its members contained in U, closed under finite unions and containing the empty region. In that version choose finitely many such interiors whose union W belongs to H, and let F be the union of the corresponding closed regions; cl W⊆F⊆U. The remainder of the proof is unchanged. For any given H,U one needs only this F and the local shrink condition on its trace, not (RCE) for all F. Note that the all-closed-F version of (RCE) is equivalent to the cofinal condition just for F=Y (closed subsets of Lindelöf traces are Lindelöf). It is the regional-basis version and the local activation lemma that avoid that stronger global condition.

**Regional detector.** If Y is regular, satisfies (RCE) and (T) (consonance of all compact-code traces), then for any fixed nonindiscrete Z, C_Z(Y) iff C(Y).

Proof: from H,U choose open W∈H with cl W⊆U (regular shrinking and Scott finite selection). First FIX the region F=cl W. By the certified constant-clopen test for C_Z choose compact A0 with W∈P_{A0}. Use (RCE) to choose A⊇A0, compact, with Eω and Lindelöf trace on F. Enlarging A only reduces the masks being tested, so W∈P_A. The theorem in §3 gives U∈Core(H,A). Invoke trace_recover and (T). The converse is consonance_all_targets.

For discrete 2, C_2 is exactly the previous constant-clopen criterion. For any nonindiscrete target, C_Z supplies that criterion, so the same proof works without changing the coding. For an indiscrete target C_Z is automatic, and this argument does not give a detector. The new sufficient condition is entirely geometric and precedes all Scott-family choices; it does not quantify over H, consonance, MeetTop, or existence of J. The theorem supplies J explicitly. (RCE) is not asserted necessary.

The cofinal enlargement can be stated in terms of label containment q[A0]⊆q[A] instead of A0⊆A; replacing A by A∪A0 preserves the labels and hence the same geometry. This permits compact lifts of enlarged label sets without choosing an arbitrary union of infinitely many compact witnesses.


### Functional-region refinement: zero-set escape suffices

For completely regular Y, the proof can be weakened further: it only needs closed regions cut out by real continuous functions. A zero-set means f^{-1}(0) for continuous f:Y→[0,1], and a cozero set is its complement. Zero-sets are closed under finite unions and intersections, and countable intersections (take a uniformly convergent weighted sum of bounded nonnegative defining functions); hence countable unions of cozero sets are cozero. No normality axiom is needed.

Replace (RCE) by: for each zero-set F and compact A0 there is a compact A⊇A0 with F∩Hull A Lindelöf and Eω holding only for sequences of ZERO-SETS D_n⊆F disjoint from Hull A. Equivalently, require local projected zero-set separation (E1 restricted to zero-sets) plus the same relative countable mask refinement E2, since F\C_n is a zero-set whenever C_n is clopen.

The actual Scott family now uses a zero-set support instead of the entire closure:

    J_z={G open: ∃ W∈P_A, ∃ zero-set D,
                   W⊆D⊆F∩G}.

Here D is not assumed compact. Given an open cover of G∈J_z, use complete regularity to cover D∩Hull A by cozero sets E_n with zero-set supports Q_n contained in selected cover members: for each point x of a chosen cover member G_i, take a continuous f:Y→[0,1] with f(x)=1, f=0 outside G_i, and E={f>1/2}, Q={f≥1/2}. Select countably many by Lindelöfness of the closed subset D∩Hull A.

Repeat the thinning argument using D_0=D\⋃E_n (a zero-set) and D_{n+1}=F\C_n (zero-sets). The common mask proves some W'=W∩⋃_{j<n}E_j∈P_A. The new support D'=D∩⋃_{j<n}Q_j is a zero-set with W'⊆D'⊆F∩⋃G_{i(j)}. Thus J_z is Scott-open and contained in P_A. To activate at U, cover U by cozero neighbourhoods with zero-set supports in U, select finitely many with union W∈H, and fix F as the union of their zero-set supports. Then choose A0 by constant-clopen compression and enlarge by the functional version of (RCE). Now U∈J_z and trace_recover applies as before.

This is a genuine weakening of which closed sets need to be controlled, not a new proof of the final compact recovery. It shows that on completely regular domains, separation of projected zero-sets (and countable joint refinement relative to the region) is enough; the code need not be globally z-closed or closed. The zero-set refinement is a written mathematical extension; the present Lean module formalizes the closed-region version, not this functional subcase.

## 5. Controls from the previous counterexample

For the interval example in TraceCounterexample.md, if A is robust for the fixed top test then ∞∈q[A]: otherwise use the mask with its finite label image. For every such anchor choose n outside its finite labels. D_n×{1} is closed, disjoint from S_A, and its image D_n has ∞ in its closure. Thus E1 fails for F=Y' at EVERY robust anchor. The local condition forbids exactly this block escape; no new counterexample is needed.

For the earlier convergent sequence and A={0}, E1 holds for the identity but E2 fails on F=Y: take the clopen complements of successive isolated singletons. No neighbourhood of 0 avoids all of them. This only diagnoses the fixed-A inference, not failure of cofinal activation or failure of consonance. The new proof selects W with closure in U before choosing A and assumes (RCE) for the chosen region; it never uses U∈P_A alone.

## 6. A genuinely nonperfect, non-P-base verification

Take B0=I∪{∞}, I uncountable discrete, with co-countable neighbourhoods of infinity (the prime base in the certified counterexample). B0 is Hausdorff, clopen-based, a P-space, consonant; its compact subsets are finite. Let H0=real separable infinite-dimensional Hilbert space ell^2. Define Y0 as the disjoint union of open copies H_i of H0, i∈I, plus a point p. A base of neighbourhoods of p consists of p together with all H_i except for countably many indices. These neighbourhoods are clopen; each H_i is clopen and has its ordinary topology. Thus Y0 is regular Hausdorff. Define q0(p)=∞, q0(H_i)=i. It is continuous and closed: a closed subset missing p meets at most countably many of the H_i, so its label image is closed in B0; an image containing ∞ is always closed. The section s0 chooses 0∈H_i and p at ∞ and is continuous.

Take Cantor space C=2^N and Y=Y0×C, B=B0×C, q=q0×id_C. Each fibre is connected, and the section s=s0×id is continuous. Clopens of Y are constant on each fibre, and their bottom traces are clopen in B; conversely clopens of B pull back. Since B is Hausdorff clopen-based, q is the canonical clopen information map up to a homeomorphism of its image. It is NOT closed: for distinct c_n→c in C and fixed i, the set {(n e_1 in H_i,c_n):n≥1} is closed in Y, while its image has missing limit (i,c). It is not perfect (noncompact fibres), and B is NOT a P-space (Cantor coordinate).

Given any compact A0⊆Y, P=q0[projection_{Y0}(A0)] is finite. Enlarge the label set to L=P×C by choosing A=A0∪s[P×C], compact. Its trace is a finite disjoint sum of H_i×C, together with {p}×C if ∞∈P. It is Lindelöf and completely metrizable, generally noncompact. For ANY closed region F, F∩S_A is closed in this trace, hence Lindelöf.

To verify Eω let D_n be closed subsets of F avoiding this trace. Each projection π_{Y0}(D_n) is closed because C is compact. Then q0[π_{Y0}(D_n)] is closed in B0 and disjoint from P. Their countable union is closed since B0 is a P-space. Choose a clopen neighbourhood N of the finite P in the complement of the union. The mask q^{-1}(N×C) contains A and avoids all D_n. Thus (RCE) is verified directly, without a global P-space or closed-map condition on q.

For any compact anchor A, not necessarily enlarged as above, q[A] is compact closed in B with finitely many B0 labels. The trace decomposes into a finite topological sum of H_i×L_i or {p}×L_∞ with compact closed L_i⊆C. Hence it is completely metrizable, and consonant by the regular Čech-complete theorem (Dolecki–Greco–Lechicki 1995, Theorem 4.1). This verifies (T) for ALL compact anchors.

Nonvacuity: B=B0×C is consonant by the classical regular-consonant × locally compact product theorem (same paper, Theorem 7.1; DOI 10.1090/S0002-9947-1995-1303118-7). The continuous section and clopen-pullback property imply C_2(Y) by the now certified section_clopen_tests and clopen_tests_iff. Our regional theorem gives consonance of Y. No prior consonance of Y was used in checking (RCE).

No local compactness of fibres is available: each H_i×{c} is a closed copy of ell^2. It is not locally compact. No perfect presentation into any Hausdorff clopen-base range is possible, because each such connected closed copy must be mapped into one compact fibre. Similarly a proper cut whose interior meets this copy would give a compact relative neighbourhood there, impossible. CE fails on the same copy: every clopen mask containing a chosen point contains the whole connected copy, so CE would force an open relative neighbourhood into a compact K intersected with that closed copy. The former LabelFirst local-compact-fibre hypothesis also fails for any clopen-base Hausdorff code, as the closed connected copy lies in a fibre, and closed subspaces of locally compact Hausdorff spaces are locally compact.

This example checks that the new sufficient condition is not simply a disguised perfect map or the earlier local-compact-fibre P-space theorem. It does not claim a new literature priority for the consonance of Y itself.

## 7. Exact boundary still open

The new bridge answers the user's concrete request for a joint Scott neighbourhood using local escape. The general P76 classification of detecting individual domains remains open. The first stronger lemma not proved here: can one replace the relative countable compatibility E2 (for a suitably enlarged compact A) by ordinary local closedness E1 alone, assuming only C_2 and (T), perhaps with regional Lindelöf traces and local shrinking? The proof of regional_thinning pinpoints the gap: each bad finite recut has a mask C_n; E1 separates one closed escape at a time but does not by itself supply a common mask avoiding the countably many F\C_n. The convergent-sequence control shows that E1 does not imply E2 for an arbitrary fixed A; it is not a counterexample to this stronger cofinal question. No assertion of impossibility or general necessity is made.

Written proof and example above are independent of Lean audit. RegionalEscape.lean formalizes the projection-to-mask bridge, the split, countable thinning, actual Scott family, joint activation and reuse of trace_recover. The book's general P76 remains open; do not modify main or the solved counter.


## 8. Exact Lean and detector verification

Local environment: no lean or lake in PATH; git ls-remote failed with DNS error (exit 128). All reported formal executions were performed in the branch-specific remote workflow, with Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

First run 49081079660: the countable regional_thinning theorem had only the allowed axioms, but the whole file failed due to unused-variable lint, an extra intro in a finite-union induction, and a dependent membership premise in the shrink induction. The three initially composite detector probes abstained. The intermediate patch at 6f63ef1eda99682a677a7fcfbb0832f01df25cc4 refined the detector premises to the actual locally established facts and fixed the finite-union binder. The final source SHA **1b07d8fe94507b491dbd6b0eb9707b17098b9228** also repaired the remaining lints/induction dependency.

**Final integrated audit passed:** [run 49081377242](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49081377242), replay job 150976939821. The source compiled without the detector and all 14 requested P76RegionalEscape named reports passed the exact axiom allowlist (propext, Classical.choice, Quot.sound; running_contains uses no axioms). In particular regional_escape_from_projection, escape_from_two_parts, escape_to_two_parts, regional_thinning, regionalCore_compact, regional_activation, cofinal_activation and regional_detector passed. The replay imports the previously certified RelationalCertificates, DirectObservation and TraceInterior source. No sorryAx in the final named reports.

**Final detector audit passed:** same run, job 150976940114, pinned independent detector checkout 16f177aeb6c95e46960547de080a3ec3c0bcb098. The three refined probes were found using bridge_discover and all three explicit terms independently recompiled with Mathlib alone:
- closedRegionEscape: IsClosed.sdiff hW hE
- localClosureBound: closure_mono hsub
- closedLindelofTrace: IsLindelof.of_isClosed_subset hL hclosed hsub

Each replay uses only the allowed axioms. The refined probe premises are supplied by elementary local arguments in the integrated proof, not extra structural hypotheses of its theorem. This verifies the three library bridges, not automatic discovery of the entire Scott argument.

Reproduce with bash research/P76MetricPaths/check-regional-escape.sh. The branch-only workflow also runs the detector via node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/RegionalEscapeProbe.lean and replays explicit terms with replay-regional-probes.py.

Formal scope: the closed-region version, local shrinking lemma, projection-to-mask implication (given a clopen neighbourhood refinement), equivalence of the two mask obligations, full Scott-neighbourhood construction and global cofinal detector are certified. The geometric reverse interpretation via the canonical cube, P-set equivalence, compact-trace finite specialization, restricted regional-basis version, zero-set refinement and Hilbert/Cantor example are written proofs, not separately Lean-certified in this session. No general P76 closure. Main and counter untouched.


## Subsequent continuation: do not derive Eω from E1

The user's Baire-space control rules out cofinal Eω even with E1, C2 and compact traces. See [MaskConvergence.md](MaskConvergence.md) for a different test-specific route: compact-open stabilization of the actual bad masks, sequential joint activation, and compact-parameter continuity. The fixed-anchor E1 thinning conjecture also fails, as the wedge diagnostic there proves even on a consonant regular domain. Choose the anchor jointly, not by assuming any individually robust anchor suffices.
