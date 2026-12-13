# P76: component recovery, finite interactions and perfect clopen quotients

Luis Noguera — written proof; independent review and Lean replay pending.
Base: 4af457c991f31137a7d8a6c8d5ebe168dca348fa, verified branch head at start.
[Printed Chapter 3, Problem 16(1), p.20](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33) asks for domain conditions with a given target Z. All implications below concern a fixed pair (Y,Z). This is not a full numbered closure.

Write C_Z(Y) for Z-consonance (compact-open k = Isbell I), and C(Y) for ordinary consonance. A compact family H is an upward closed family of opens satisfying the finite-subunion condition. Use the archived [RelationalCertificates](../../solved/derived/RelationalCertificates/RelationalCertificates.lean) theorem compresses_iff_topologies to express C_Z(Y) by finite compact-open observations at each Isbell subbasic test [H,W]. The ordinary implication C(Y) => C_Z(Y) is consonance_all_targets. Ordinary consonance is equivalent to C_S(Y) by sierpinski_topology_detector (P62–63).

## 1. Finite-subsum criterion (arbitrary targets, arbitrary sums)

Let Y be the topological sum of spaces Y_i for i in J, and Y_F the subsum on a finite F ⊆ J. Then

    C_Z(Y) iff C_Z(Y_F) for every finite F.
    C(Y) iff C(Y_F) for every finite F.

A clopen subspace A of Y inherits C_Z. If A is empty the function space is a singleton. Otherwise A is a retract of Y: choose a in A and use the identity on A and the constant a on its clopen complement. More generally C_Z descends along any continuous retraction r:Y→A with continuous section s. Indeed, for a compact family H on A let L={V open in Y: s^{-1}(V) in H}. This is compact because inverse images preserve opens, inclusions and arbitrary unions (lift each finitely selected preimage to an original open). Given f:A→Z with f^{-1}(W) in H, f∘r passes the lifted test [L,W]. Finite compact observations (K_j,W_j) there pull back to observations (r[K_j],W_j) on A. Any g passing them has g∘r passing [L,W], hence g passes [H,W], using r∘s=id. The archive's compression equivalence proves the assertion. In particular this proves necessity for each clopen finite subsum.

For sufficiency suppose C_Z(Y_F) for every finite F. Fix f:Y→Z and H,W with U=f^{-1}(W) in H. The opens U∩Y_i cover U. Compactness of H gives a finite F with U∩Y_F in H (even if the selected subunion is empty). Set A=Y_F and H_A={V open in A : V, included into Y, belongs to H}. Inclusion is open and preserves unions and inclusions, hence H_A is compact, and f|A passes [H_A,W]. Use C_Z(A) to get finitely many compact tests there. Regard their compact sets as compact subsets of Y. Every continuous g passing the tests has g^{-1}(W)∩A in H; upward closure gives g^{-1}(W) in H. This proves C_Z(Y). Applying the Sierpinski theorem from P62–63 in both directions yields the ordinary criterion (or use consonant_open_embedding for necessity).

If Z is empty and the domain nonempty, C(Y,Z) is empty, so k=I; if the domain is empty, C(Y,Z) is a singleton, even for empty Z. Both cases have a unique topology. The proof does not choose an element of Z. This also covers the empty index set.

**Why single components are insufficient.** A published counterexample is the sum of the Fréchet fan and the irrationals, each consonant, whose sum is dissonant (see [Products of consonant spaces and Čech complete spaces, 2025](https://doi.org/10.1016/j.topol.2025.109495), introduction; and [Nogura–Shakhmatov, 1997](https://www.sciencedirect.com/science/article/pii/0166864195000984)). With Z=S this refutes the unrestricted componentwise C_Z assertion as well. The compact family can couple two summands; a finite support is not the same thing as independent observations on each summand.

It even yields a counterexample whose summands are open path components, without separation assumptions. Replace each of the two consonant summands B by the archived GenericExtension.Space B (P62–63/P74): add b with only the full space as an open neighborhood, retaining all original opens. This extension is consonant: if U in H omits b, restrict H to the open B; if U contains b it is the full extension and the compact singleton {b} generates H there. It is path-connected because the map sending t=0 to b and t>0 to any given x in B is continuous. The new sum contains the original dissonant sum as an open subspace, so consonant_open_embedding proves it is dissonant. Each of its two path components is consonant and S-consonant. This last counterexample is non-Hausdorff; no claim is made that the same construction gives completely regular path components.

## 2. The exact fixed-domain statement for open path components

Suppose each path component P_i of Y is open (hence clopen). If Z has no distinguishing path, any continuous f:Y→Z has constant open-membership on each P_i. Choose b_i in each nonempty component. The P74 evaluation identity, now applied piecewise, is

    ev^{-1}(W) = union_i ([{b_i},W] × P_i).

Each rectangle is open in k×Y; therefore k=I=splitting by the archived split_le_conjoining, isbell_splitting, is_finer_co and split_finest. No separation assumption on Y or Z is needed. Equivalently, for k and I alone, a compact family at f^{-1}W chooses finitely many full components, so finitely many singleton tests suffice. If Z is empty the statement is vacuous on the empty function set, or trivial if Y is empty.

For completely regular Y with open path components and fixed Z, the exact answer to P76 in this family is therefore

    (C_Z(Y) => C(Y))
      iff (Z admits a distinguishing path OR every finite subsum of path components is consonant).

If Z admits such a path, use the existing path_domain_detector. If no path exists, C_Z(Y) always holds, and the finite-subsum theorem is necessary and sufficient for the conclusion. One may use the same condition under the antecedent alone. If all path components are locally compact Hausdorff, their sum is locally compact Hausdorff and hence consonant; the implication holds even for empty Z. This special case does not justify replacing finite subsums by individual components in general.

## 3. Non-open components: exact failures

Let Y=Q×[0,1], with Q the usual rational line. The path components and connected components are {q}×[0,1] (projection of any connected subset to Q is a singleton). They are compact and consonant, hence C_Z for every Z. None is open. Yet Y is dissonant: Q is a retract by projection and the section q↦(q,0), and the domain-retract lemma from the previous P76 proof applies. Q dissonance is the published Costantini–Watson input ([exposition](https://topology.lmf.cnrs.fr/q-is-not-consonant-the-costantini-watson-argument/)).

The compact set ({0}∪{1/n:n≥1})×{0} meets infinitely many components. Hence the finite-support argument for compact-open tests on sums fails here. A componentwise assignment to Z=2 (discrete) with value 1 only on the component over 0 is not continuous, even though every component restriction is. Thus the unrestricted product of component function sets loses the continuity compatibility across components.

Below we prove that Y is not 2-consonant, despite each component being 2-consonant. The example Q alone also refutes both componentwise implications using singleton components and the already certified clopen_domain_detector. The mixed example with intervals makes clear that the failure persists with genuine paths.

## 4. A perfect-quotient transfer (new route to the fixed-pair question)

Let q:Y→B be a continuous closed surjection with compact fibers (a perfect map). Define the upper saturated observation

    q#(U) = B \ q[Y\U] = {b : q^{-1}{b} ⊆ U}.

For open U it is open, it is monotone, and q#(q^{-1}V)=V by surjectivity. Most importantly, for any family of opens U_i,

    q#(union_i U_i) = union_{F finite} q#(union_{i in F} U_i).

Proof: any fiber contained in the full union is compact, hence covered by finitely many U_i. This is the finite-fiber obligation missing when components are non-open. It does not assert that q# preserves individual unions.

**Descent for any fixed Z.** If H is a compact family on B, L={U open in Y : q#(U) in H} is a compact family. For the finite-subunion axiom apply compactness of H to the union on the right of the displayed identity. It selects finitely many finite subunions; unite their index sets and use upward closure. For f:B→Z with f^{-1}W in H, the composite f∘q passes [L,W]. C_Z(Y) gives finitely many observations (K_j,W_j). Send them to (q[K_j],W_j) on B, which are compact by continuity. If g:B→Z passes those observations then g∘q passes [L,W]. Since q#((g∘q)^{-1}W)=g^{-1}W, it passes [H,W]. Therefore

    C_Z(Y) => C_Z(B)

for every Z, even empty or non-T0, without path-connectedness of fibers.

**Ascent for targets unable to distinguish fibers.** Assume each fiber is path-connected and Z has no distinguishing path. Any continuous f:Y→Z has constant open-membership on each fiber. Choose s(b) in each fiber and put f_bar=f∘s; no continuity of s is assumed or needed. For every open W, q^{-1}(f_bar^{-1}W)=f^{-1}W. As a closed continuous surjection q is a quotient, so f_bar is continuous. It need not give equality of values with f on Y if Z is non-T0, but every test depends only on open-membership.

For a compact family H on Y, M={V open in B : q^{-1}V in H} is compact by preimage preservation of arbitrary unions. If C_Z(B) holds and f passes [H,W], compress the corresponding test [M,W] at f_bar to finitely many (L_j,W_j). Lift these to (q^{-1}L_j,W_j) on Y; all are compact because a perfect map has compact preimages of compact sets. For clarity, an open cover of q^{-1}L can be reduced to finitely many members over each fiber, yielding a neighborhood q#(finite union) of its label; compactness of L then selects finitely many such neighborhoods. Any g passing the lifted observations has g_bar passing the tests on B and consequently g passes [H,W]. Thus

    C_Z(Y) iff C_Z(B)  (path-connected fibers and no distinguishing path in Z).

This proof handles non-T0 Z and empty Z; factorization is observational, not equality of functions unless Z is T0.

## 5. Ordinary consonance reflected by perfect maps

For regular Y, C(Y) iff C(B) for perfect q. This invariance/inverse-invariance is known in the literature ([A note on consonance of G-delta subsets](https://www.researchgate.net/publication/242993985_A_note_on_consonance_of_G_d_subsets)); here is a direct proof to keep the precise dependencies explicit.

Descent follows from section 4 for S using P62–63. For ascent take H compact on Y, U in H. Regularity gives a cover of U by open sets with closures contained in U; H selects a finite union V in H with A=cl V⊆U. Instead of restricting the quotient to q[A], work directly on B with the compact family

    M={O open in B : V∩q^{-1}(O) in H}.

The operation O↦V∩q^{-1}O preserves arbitrary unions, inclusions and openness. M contains B. Consonance of B gives compact L⊆B such that every open superset of L belongs to M. Put K=A∩q^{-1}L. It is compact by the compact-preimage argument of section 4 and closedness of A, and lies in U. For every open O' in Y containing K, the set

    T = B \ q[A\O']

is open because q is closed and A\O' is closed in Y. It contains L: if b∈L had a preimage x∈A outside O', then x∈K⊆O', a contradiction. Also V∩q^{-1}T⊆O'. Thus T∈M implies O'∈H. K generates H at U. This shorter proof does not need a separate closed-heredity theorem or a quotient restricted to a closed subspace.

## 6. Return to the actual P76: a structural domain condition

**Theorem.** Let Y be regular and admit a perfect surjection onto a space B with a clopen base. For every fixed nonindiscrete Z,

    C_Z(Y) iff C(Y).

Proof: choose p,q in Z distinguished by an open W. C_Z(Y) gives C_Z(B) by section 4, which gives C(B) by the archived clopen_domain_detector (P76/P62–63). Section 5 reflects consonance to Y. Conversely apply consonance_all_targets. No assumption about path components or a distinguishing path of Z is needed in this theorem.

For an indiscrete Z all domains are C_Z, including empty Z, since all preimages of opens are either empty or full; thus for this same family the exact fixed-pair implication is

    (C_Z(Y) => C(Y)) iff (Z is nonindiscrete OR C(Y)).

In particular this covers regular spaces whose path-component quotient is perfect and zero-dimensional, even with non-open path components; and all B×K with B clopen-base regular and K nonempty compact Hausdorff. For completely regular Y, the prior path_domain_detector independently handles every Z with a distinguishing path; the new quotient condition is needed only when no such path exists. For Z=2 and B=Q, section 4 and clopen_domain_detector give non-2-consonance of Q×[0,1], agreeing with the control in section 3. This is distinct from the open-component case, where Z=2 gives automatic Z-consonance.

**Adversarial control for removing compact fibers.** The previous planar spine X=(Q×R)∪(R×{0}) has one path component; its quotient onto a point is closed and continuous but not perfect (X is noncompact). The point has a clopen base, yet X is 2-consonant and dissonant. Thus one cannot simply drop compact fibers from the theorem, even for a closed path-component quotient and a metrizable domain.

## Verification and scope

Explicitly reused: compresses_iff_topologies, consonance_all_targets, sierpinski_topology_detector, consonant_open_embedding, clopen_domain_detector, path_domain_detector, and the P74 splitting bounds and singleton evaluation mechanism. The written perfect invariance argument is classical, not claimed as original; the contribution is its combination with the fixed-target finite observation transfer, the exact finite-subsum reduction, and the precise failure tests. Literature priority not established.

This run could not execute Lean or bridge_discover: Node is installed, Lean and Lake are absent, and git ls-remote to GitHub failed DNS resolution. The connector supports repository writes only; no new detector result, axiom audit or end-to-end compilation is claimed. See Components.lean for candidate proof kernels and ComponentProbe.lean for the unexecuted search input. The main branch and solved counter are untouched. General P76 outside the proved families remains open; in particular, a general nonperfect component quotient and general finite intercomponent compatibility are not classified.

### Reproduction

Candidate declarations: [compresses_of_finite_pieces and z_consonant_retract](Components.lean); [upper_finite, upper_family and z_consonant_perfect_descends](Components.lean); [compact_preimage, consonant_perfect_preimage and perfect_clopen_detector](PerfectRecovery.lean); [harmonic_open_chain_cover, individual_open_chain_cover and empty cases](OpenPaths.lean). The full written finite-subsum iff uses the elementary clopen retraction; the written observational ascent of section 4 is not formalized here. Do not label any candidate as audited.

    bash research/P76MetricPaths/check.sh
    bash research/P76MetricPaths/check-components.sh

Separate detector checkout (16f177aeb6c95e46960547de080a3ec3c0bcb098 with the pinned Mathlib cache):

    node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/research/P76MetricPaths/ComponentProbe.lean

The new probes address openness of the upper observation and compactness of a closed cut. The terms in the candidate source are handwritten; no trace was produced by the detector. The original Core is unchanged.
