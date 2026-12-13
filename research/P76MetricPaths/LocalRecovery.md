# P76: local Scott lifts and relative proper cuts

Luis Noguera — written proof, Lean candidates not compiled.

Base: e1e890b7bec3ac01cad783f9d70d3e8d2242299d, verified branch head.
[Printed Chapter 3, Problem 16(1), p.20](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33) asks for conditions on a domain Y with a fixed target Z such that Z-consonance implies consonance. This manuscript establishes a sufficient domain condition strictly broader than the perfect-clopen presentation condition of [Components.md](Components.md), not a complete solution.

Notation: C_Z(Y) means compact-open = Isbell on C(Y,Z); C(Y) means consonance. Compact families are Scott-open families of opens (upward closed and inaccessible by directed unions, equivalently the finite-subunion test). Use the archived [compresses_iff_topologies, clopen_domain_detector, consonance_all_targets](../../solved/derived/RelationalCertificates/RelationalCertificates.lean), and the candidate [transport_compact, image_family, compresses_descend, finite_support](Components.lean) and [shrink_family](PerfectRecovery.lean) from the previous checkpoint. Their mathematical proofs are in the corresponding manuscripts; no new formal audit is claimed.

## 1. Descent: local Scott lifts suffice

Let q:Y→B be continuous and onto. Write (SL) for the following local condition: for every compact family H on B and V∈H, there is a compact family L on Y with q^{-1}V∈L and with q^{-1}W∈L implying W∈H for every open W in B.

This is precisely the statement that the continuous order embedding q^{-1}:O(B)→O(Y) is a topological embedding for the Scott topologies. Continuity follows because inverse image preserves inclusion and arbitrary unions; injectivity follows from surjectivity. The local lift is exactly the subspace-topology condition. Equivalently, every H is the inverse image of one compact family on Y: take the union of all the local lifts for H. Arbitrary unions of Scott-open families are Scott-open. Each V∈H belongs to the pulled back union and no V outside H does.

Assume C_Z(Y), and fix f:B→Z, W open in Z and f^{-1}W∈H. Apply (SL) at V=f^{-1}W. The composite f∘q passes [L,W], so finite compact-open observations (K_j,W_j) on Y suffice by compresses_iff_topologies. On B use (q[K_j],W_j); these are compact by continuity. If g passes these, g∘q passes [L,W], so q^{-1}(g^{-1}W)∈L and g^{-1}W∈H. Thus C_Z(B). This is exactly the finite-observation transport in compresses_descend, with its exactness premise needed only for compact families. The local-lift candidate below repeats that short transport with exactness on compact families; the open-map candidate imports compresses_descend verbatim.

**Concrete sufficient property A: q is open.** For every H take L={U open in Y:q[U]∈H}. Direct image preserves unions and inclusions, and q[U] is open. Hence L is compact (transport_compact/image_family). Surjectivity gives q[q^{-1}V]=V; the exact lift identity holds without compact fibres. This proof applies even to empty spaces/targets.

**Concrete sufficient property B: q admits continuous local sections over an open cover (B_i) of B.** Let s_i:B_i→Y satisfy q∘s_i=id on B_i. Set T(U)=union_i s_i^{-1}(U), interpreting these relative opens as opens in B. T preserves arbitrary unions, is monotone, sends opens to opens, and T(q^{-1}V)=V. Thus L={U open:T(U)∈H} works globally. No global section, open-map premise or compact-fibre premise is required. A closed surjection or an arbitrary quotient is not asserted to have (SL).

## 2. Ascent: relative proper cuts

For a continuous q:Y→B call A⊆Y a proper cut if:

* A is closed in Y;
* q[D] is closed in B for every closed D⊆Y contained in A;
* A∩q^{-1}{b} is compact for every b∈B.

Equivalently q restricted to the closed subspace A is closed as a map to B and has compact fibres; it need not be surjective. The second condition includes closedness of q[A]. Empty cuts are allowed.

Finite unions of proper cuts are proper: for closed D contained in A_1∪A_2, D=(D∩A_1)∪(D∩A_2); each term is closed and its image closed. The fibre of a finite union is the finite union of the corresponding compact fibre cuts.

The compact-preimage argument of PerfectRecovery.lean applies on A. Explicitly, if L is compact in B, then A∩q^{-1}L is compact. Given an open cover of this set, for each b∈L choose finitely many members covering A∩q^{-1}{b}, with union E_b. The open T_b=B\q[A\E_b] contains b because A\E_b is closed in Y and contained in A. Every point of A over T_b lies in E_b. A finite collection of the T_b covers L; the corresponding finite union of the selected open-cover members covers A∩q^{-1}L. This is a cut-relative use of upper observations, not the global q# identity.

Suppose now Y is regular and

    (PC) Y = union {int(A) : A is a proper cut for q}.

In particular, q is locally proper in the explicit closed-carrier sense above. Neither q itself nor its entire fibres need be closed-map compact carriers. If C(B), then C(Y), as follows.

### 2.1 Choose a proper carrier before choosing the compact label set

Fix H compact on Y and U∈H. The opens U∩int(A), for all proper cuts A, cover U. Compactness of H selects finitely many of them whose union U_0 belongs to H. Let A be the finite union of their proper cuts. Then A is proper, U_0⊆A and U_0⊆U.

By regularity and the already established shrink_family lemma, choose V∈H with closure(V)⊆U_0. In particular D=closure(V) is a closed subset of A and lies in U. This is the new selection step: we do not try to preserve all of any fibre. We choose the closed carrier relative to H and U before projecting the test.

### 2.2 Recover the original test, not just a fibre hit

On B define M={O open in B: V∩q^{-1}O∈H}. It is compact by transport_compact, since intersection with fixed V after taking preimages preserves opens, inclusions and arbitrary unions. It contains B because V∈H.

By C(B) obtain compact L⊆B such that every open O containing L belongs to M. Set

    K = D ∩ q^{-1}L.

Since D⊆A, K is the intersection of the compact A∩q^{-1}L with the closed D. Hence compact, and K⊆U.

Let G be ANY open in Y containing K. The set D\G is closed in Y and contained in A, so

    T = B \ q[D\G]

is open. It contains L: a b∈L in q[D\G] would have a preimage in D∩q^{-1}L=K outside G. Moreover V∩q^{-1}T⊆G, since V⊆D. Therefore T∈M implies V∩q^{-1}T∈H, and upward closure gives G∈H. This is the exact original generator condition, not merely existence of a compact meeting fibres.

The same proof works under the weaker test-relative premise: for every H,U∈H there is V∈H with closure(V)⊆U contained in a proper cut. (PC) implies that premise; we make no claim of necessity.

## 3. Combined theorem at the scope of P76

Let Y be regular and admit a continuous surjection q:Y→B with a clopen basis on B, such that (SL) and (PC) hold. For example it suffices that q be open or have local continuous sections, and that its proper cuts have interiors covering Y.

For any fixed nonindiscrete target Z,

    C_Z(Y) iff C(Y).

Indeed C_Z(Y) descends to C_Z(B) by §1; choose an open of Z distinguishing two points and apply the archived clopen_domain_detector on B; §2 lifts C(B) to C(Y). The converse is consonance_all_targets (P62–P63). The implication is a sufficient domain condition for the original P76, not a universal classification of targets. For a fixed indiscrete target, including the empty space, C_Z(Y) holds automatically, and the implication is equivalent to C(Y). Targets admitting a distinguishing path already fall under the previous path_domain_detector on completely regular spaces; no such path is needed here.


## 3.1 A single two-sided proper-cut condition, without openness of q

The descent also follows from the same proper cuts if their image interiors cover B:

    (IC) B = union {int_B(q[A]) : A is a proper cut for q}.

Fix H compact on B and V∈H. By (IC) the open sets V∩int_B(q[A]) cover V. Select finitely many with union in H and put A equal to the union of their proper cuts. Set D=int_B(q[A]). Upward closure gives V∩D∈H. For open U⊆Y define

    T_A(U)=D \ q[A\U].

T_A(U) is open: A\U is closed and contained in the proper cut A. It is monotone. For any family of opens U_i, compactness of A∩q^{-1}{b} for b∈D gives

    T_A(union_i U_i) = union_{F finite} T_A(union_{i∈F} U_i).

This is the old upper-family argument restricted to the chosen carrier. It does not force compactness of the whole fibres. Consequently L={U open in Y:T_A(U)∈H} is Scott-open: if a union passes, apply the finite-union property of H to the right side, then unite the finitely many finite index sets and use monotonicity.

For every open W⊆B,

    T_A(q^{-1}W)=D∩W,

since each b∈D belongs to q[A]. Therefore q^{-1}V∈L, and q^{-1}W∈L implies D∩W∈H, hence W∈H. This is exactly the local lift (SL).

**Corollary (two-sided proper-cut presentation).** For a regular domain Y and a continuous surjection q onto a clopen-base space B, it suffices that the interiors of proper cuts cover Y and the interiors of their images cover B. No global open map, closed map, section or compact-fibre condition is required. This includes the previous perfect-map case (A=Y) and the open-map case above (image interiors cover B by openness). This corollary is written only in this round.

As a control showing the map hypotheses really differ, let E={0}∪{1/n:n≥1} and let C be the disjoint sum of two compact convergent sequences formed by the even and odd terms of E, retaining a separate limit in each. Let r:C→E identify the two limits and map every isolated point to its original term. This is continuous and closed, but is not open: a small neighborhood of just one limit has image missing infinitely many terms of the other sequence. It has no continuous local section at 0: every section must choose the two alternating sequences, which cannot converge in the disjoint sum to either limit. For Y=Q×C×R and B=Q×E use q(a,c,t)=(a,r(c)). This q is continuous onto, not open, and has no local continuous section at any (a,0) (restrict a putative section to the slice {a}×E near 0 and project it to C). The closed cuts Q×C×[-n,n] are proper and have image all of B: the restricted map is the product of the identity of Q with a perfect map from the compact C×[-n,n] to the Hausdorff E; closedness follows by the compact-fibre tube argument. Their interiors cover Y. The closed lines {a}×{c}×R again rule out every perfect presentation onto a clopen-base space. This example checks the genuine enlargement even when the new map is neither open nor locally split.


## 4. Strict expansion: no perfect presentation, not merely a bad q

Take Y=B×R with B any nonempty regular space with a clopen base, q the projection. It is continuous, open, surjective. Every strip A_n=B×[-n,n], n≥1, is closed and proper: projection of any closed subset of A_n is closed by compactness of [-n,n] (the tube argument), and its fibres are compact intervals. The interiors of A_n cover Y. No fibre of q is compact.

Take specifically B=Q with its usual topology. Y is metrizable, has no clopen basis, and has non-open path components {b}×R. The earlier path-target detector does not apply for fixed Z=2 discrete. No perfect surjection p from Y onto ANY clopen-base space D exists: since Y is T1 and p is closed and onto, D is T1 (images of singleton closed sets are closed); a T1 clopen-base space is totally disconnected. Each closed connected line {b}×R must therefore be mapped to a single point. A compact fibre containing this closed noncompact line is impossible. This establishes strict enlargement of the earlier domain class, not merely that the chosen projection is nonperfect.

For this dissonant example the new detector implies Y is not 2-consonant. Independently, Q is a retract and is dissonant by the published Costantini–Watson result (https://topology.lmf.cnrs.fr/q-is-not-consonant-the-costantini-watson-argument/), and the old clopen detector plus the retract descent already gives failure of 2-consonance. The example therefore checks both directions consistently. The new theorem concerns every domain satisfying (SL)+(PC), not only this product. The product case of ordinary consonance with a locally compact regular factor is classical (Dolecki–Greco–Lechicki, Trans. AMS 347 (1995), DOI 10.1090/S0002-9947-1995-1303118-7); no historical priority is claimed for the separate transports or for the combined condition.

## 5. Controls for the missing inference

* Open-map descent alone cannot give ascent: the previous path-connected dissonant planar spine projects openly onto a singleton. For Z=2 it is Z-consonant but dissonant. It cannot satisfy (PC) for that constant map, since proper cuts would be compact and their interiors would give local compactness.
* Merely finding a compact meeting every fibre over L does not suffice, even for q:R→{*}. For H the opens containing {0,1}, choose V=(-1,2), L={*}, K={0}. It meets the required fibre but G=(-1/4,1/4) contains K and is not in H. Section 2 prevents this by using the entire intersection D∩q^{-1}L of the chosen closed carrier, and proving the open-set inclusion for every G.
* (SL) alone says nothing about the ascent, and (PC) alone is not asserted to give (SL). The remaining general problem is to recover tests when no proper-cut interiors cover the domain (or no test-relative proper cut exists). The proof does not assume the desired consonance of Y in its hypotheses.

## 6. Verification status

This session read the four requested checkpoint files and detector guide; the branch head initially matched exactly. Node v22.16.0 is installed; lean and lake are absent. git ls-remote to GitHub failed with DNS resolution error. Both requested bash commands were attempted locally and exited 127 because the checkout files were unavailable. No Lean compilation or bridge_discover run occurred. Repository writes use the GitHub connector. New proof kernels and probes are candidates, not certificates; no new axiom audit, detector trace, or numbered closure is claimed. Main and the counter remain unchanged.

### Reproduction of the new kernels

* [LocalRecovery.lean](LocalRecovery.lean): candidate declarations `scott_descend`, `open_descend`, `properCut_compact`, `proper_shrink`, `consonant_cut_ascent`, `scott_cut_clopen_detector` and `open_cut_clopen_detector` (14 expected axiom reports in total). The local-section case and the two-sided proper-cut corollary are written only.
* [LocalRecoveryProbe.lean](LocalRecoveryProbe.lean): unexecuted probes for the saturated image identity, closed difference and compact closed cut.
* [check-local-recovery.sh](check-local-recovery.sh): ordinary replay, warnings as errors and standard-axiom allowlist, with no search tactic.

Run in the configured research checkout:

    bash research/P76MetricPaths/check.sh
    bash research/P76MetricPaths/check-components.sh
    bash research/P76MetricPaths/check-local-recovery.sh

In the independent detector checkout pinned to 16f177aeb6c95e46960547de080a3ec3c0bcb098:

    node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/research/P76MetricPaths/LocalRecoveryProbe.lean

No output file or success trace is claimed; the terms are handwritten.
