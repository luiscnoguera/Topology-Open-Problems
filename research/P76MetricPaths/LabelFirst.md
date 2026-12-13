# P76: choose the compact label set first

Luis Noguera — written proof; Lean candidates pending compilation and independent review.
Base: 4020a8b37c6f3fb21305f5c057c5163e1da7f030 (verified branch head).
Printed Chapter 3, Problem 16(1), p.20. Fixed target Z, individual domain Y. Retain open-map descent from LocalRecovery.md; change only ascent. No numbered closure.

## 1. Exact recovery lemma

Let H be a compact family of opens on Y, U in H, q:Y→B continuous. Suppose L⊆B, W open, K compact, K⊆U, and

(1) W∩q^{-1}O ∈ H for every open O containing L;
(2) for every open G containing K there is open O containing L with W∩q^{-1}O⊆G.

Then K generates H at U: apply (1) and (2) to the same O and use upward closure of H. Condition (2) is equivalent to L∩cl_B(q[W\G])=∅ for each such G. No requirement that q[K]=L. This is the first Lean lemma in LabelFirst.lean.

## 2. Independent structural hypotheses

Let Y be regular Hausdorff, B a Hausdorff P-space (countable intersections of opens are open), and q:Y→B continuous and closed. Assume the fibres of q are locally compact and Lindelöf, in their relative topology. Neither compact whole fibres, proper carriers over B, nor locally compact Y is assumed.

Every compact subset of B is finite: every countable subset is closed, since its complement is a countable intersection of open singleton complements; every countable subset is also discrete by applying this to its punctured subsets. An infinite compact subset would have a countably infinite closed discrete subset, impossible.

When B is consonant, C(Y) follows by the following label-first proof. For the P76 application, additionally assume q open and onto and B has a clopen basis. Then consonance of B will be obtained from the fixed-target hypothesis rather than imposed in the domain condition.

## 3. Choose L before any thinning

Fix H compact on Y and U∈H. Use shrink_family to choose V∈H with D=cl(V)⊆U. Transport H by O↦V∩q^{-1}O, using transport_compact from Components.lean. The resulting compact family M on B contains B. Consonance gives compact L⊆B with

    for every open O⊇L, V∩q^{-1}O∈H.   (*)

Fix this L throughout. It is finite. If L=∅, (*) at O=∅ implies ∅∈H, so take W=K=∅.

## 4. Produce countably many candidate thinnings only over L

For each b∈L let F_b=q^{-1}{b}. It is closed. The set D_b=D∩F_b is closed in the Lindelöf fibre and therefore Lindelöf.

For every x∈D_b, use local compactness in F_b to choose a relatively open neighbourhood with compact closure C in F_b. Choose an ambient open O containing x whose trace on F_b lies in C; intersect O with Y\q^{-1}(L\{b}) and use regularity of Y to choose E open containing x with cl_Y(E)⊆that intersection. Then cl_Y(E)∩q^{-1}L is a closed subset of C, hence compact. Crucially cl_Y(E) itself need not be compact, and no condition on the other fibres is asserted.

Each D_b is covered by such E. Select a countable subcover by Lindelöfness. Since L is finite, obtain a countable collection E_i (pad with empty sets if finite) covering D∩q^{-1}L, each with compact closure trace over L. Replace E_i by its finite running unions E_n; then E_n is increasing, open, and cl(E_n)∩q^{-1}L remains compact by finite unions. Put W_n=V∩E_n.

Define the clopen-cut starting neighbourhood: B\q[D\union_n E_n] is open by closedness of q and contains L. By the clopen basis and compactness of L choose a clopen neighbourhood C_0 of L inside it. (The proof only needs an open neighbourhood, but clopen cuts make the requested compatibility explicit.)

For all x∈V with q(x)∈C_0, x belongs to some E_n, since otherwise x∈D\union E_n. Thus

    V∩q^{-1}C_0 = union_n (W_n∩q^{-1}C_0).

## 5. One finite selection preserves (1) for every cut

Suppose no W_n satisfies (1). For each n choose an open O_n⊇L with W_n∩q^{-1}O_n not in H. Shrink O_n to a clopen C_n containing L (finite cover by clopen neighbourhoods of L). Then W_n∩q^{-1}C_n is not in H, by upward closure.

Set C_* = C_0 ∩ intersection_n C_n. It is clopen, because B is a P-space, and contains L. By (*), V∩q^{-1}C_* belongs to H. By the covering equality above it is the increasing union of W_n∩q^{-1}C_*. Scott openness selects one n such that W_n∩q^{-1}C_*∈H. As C_*⊆C_n, upward closure gives W_n∩q^{-1}C_n∈H, contradiction.

Hence there is a SINGLE finite stage n for which (1) holds for every open O⊇L. This is the new countable-uniformization lemma. The same proof works without the clopen assumption by using the open O_n directly; the clopen assumption is needed for the P76 detector.

## 6. The same finite stage gives (2)

Set W=W_n and K=cl_Y(W)∩q^{-1}L. The latter is a closed subset of the compact cl_Y(E_n)∩q^{-1}L, and lies in D⊆U.

For an arbitrary open G⊇K, the closed set cl_Y(W)\G has closed image under q, disjoint from L. Thus

    O = B \ q[cl_Y(W)\G]

is open, contains L, and W∩q^{-1}O⊆G. In particular L∩cl_B(q[W\G])=∅, since q[W\G] is contained in the closed image used above. This proves (2) for the very W that already satisfies (1). The recovery lemma proves K generates H. No proper cut over the whole base was used.

## 7. P76 conclusion

For a fixed nonindiscrete target Z, if a regular Hausdorff Y admits a continuous open closed surjection q onto a Hausdorff P-space B with clopen basis, with locally compact Lindelöf fibres, then

    C_Z(Y) iff C(Y).

Use open_descend from LocalRecovery.lean, then the archived clopen_domain_detector on B, then §§1–6. The converse is consonance_all_targets. The assumption C(B) in the ascent is obtained from C_Z(Y); it is not a circular assumption on Y. For indiscrete Z (including empty), C_Z(Y) is automatic and the implication is equivalent to C(Y). No assertion of necessity of this sufficient domain condition.

## 8. Strictness: a domain outside ALL former proper-cut presentations

Let I be an uncountable set, B=I∪{∞}, where all points of I are isolated and neighbourhoods of ∞ contain ∞ and all but countably many points of I. This is the one-point Lindelöfization of an uncountable discrete space. B is Hausdorff, a P-space and has a clopen basis: countable complements of neighbourhoods of ∞ are open, and isolated singletons are clopen.

For completeness B is consonant, proved without a literature assumption. Fix H compact on B and U∈H. If ∞∉U, the singleton cover of U yields a finite generator. Otherwise suppose no finite subset of U generates H. For each finite F⊆U\{∞}, choose an open O_F⊆U containing F∪{∞} but not in H (intersect a counterexample open with U). Construct C_0=∅ and
    C_{n+1}=C_n ∪ union{U\O_F : F a finite subset of C_n}.
Each C_n is countable and avoids ∞. Let C=union C_n and A=U\C. Then A is open and contains ∞. For every finite F⊆C, U\O_F⊆C, so A∪F⊆O_F and A∪F∉H. The directed union of these opens is U, contradicting Scott openness. Thus a finite compact generator exists.

Construct Y={p} ⊔ (I×R) as a set. Each fibre R_i={i}×R is open and has the usual real topology. A neighbourhood of p must contain p and every point of R_i for all but countably many i. More explicitly the basis at p is {p}∪union_{i∉J}R_i for countable J⊆I. These are clopen, the R_i are clopen, and each R_i is regular Hausdorff; hence Y is regular Hausdorff. The point p has no compact neighbourhood: every neighbourhood contains a closed noncompact line.

Define q(p)=∞ and q(i,t)=i. This is continuous, onto and open, directly from the basis. It is closed: if a closed F misses p, it is confined to countably many fibres, so q[F] is a countable subset of I and is closed in B. If p∈F, its image contains ∞ and is closed because the complement consists of isolated points. The fibres are singletons or real lines, all locally compact Lindelöf. Thus the new theorem applies (and B's consonance also independently gives C(Y)).

But no proper-cut neighbourhood of p can exist for q: it would contain an entire noncompact fibre R_i. Stronger, NO continuous map r:Y→D into a clopen-base space D can have a proper cut A with p∈int(A). Such A would contain an entire R_i. Since A is a proper cut, r maps each singleton of R_i to a closed singleton of D. Distinct such image points are separated by clopen sets (using the base and closed singletons). The image of connected R_i cannot contain distinct such points. Hence R_i⊆A∩r^{-1}{d} for some d. R_i is closed in Y, noncompact, and the cut fibre would be compact: contradiction. This argument even covers non-T1 clopen-base D. In particular Y has no previous proper-cut cover for ANY clopen-base presentation, and no perfect clopen-base presentation; it does not have a clopen basis itself (it contains open real lines). The distinguishing-path target route does not apply to discrete Z=2. The example is not claimed to be dissonant; it is consonant by the proof.

## 9. Why relative local compactness is not a disguised old premise

The user's point-family control is correct: requiring a neighbourhood of each H-test inside a global proper cut implies ProperCutCover by H={opens containing y}. This new proof never constructs such a cut.

In fact the requested pair (1)+(2) itself forces relative local compactness of fibres if it is to hold for every point test on a Hausdorff Y. For H={opens containing y}, (*) implies q(y)∈L (otherwise O=B\{q(y)} violates it). Condition (1) at O=B implies y∈W. Condition (2) implies W∩q^{-1}{q(y)}⊆K: if x in that trace lies outside K, choose G=Y\{x}, and every O containing L still contains q(x). Since K is closed compact, the closure of this relative neighbourhood in the closed fibre is compact. Therefore relative local compactness is a necessary restriction of this exact fixed-W recovery scheme, not an ambient compact-neighbourhood assumption. Our example shows it does not force proper-cut covers.

## 10. Formal and execution boundary

LabelFirst.lean first states recovery_from_two_tests, then the countable uniformization, compact trace construction and combined detector. The countable-open-intersection and compact-finite hypotheses are explicit; the mathematical deduction of compact-finite from Hausdorff P-space and the example are written, not claimed as formal certificates. The fibre assumptions are expressed using the standard ambient-open formulations of relative compact neighbourhoods and countable subcovers of closed fibre traces. No answer-dependent proper-carrier premise.

This session verified the branch head, read LocalRecovery.md and LocalRecovery.lean, and attempted bash research/P76MetricPaths/check-local-recovery.sh. It exited 127 because the checkout does not exist in the execution environment. lean and lake are absent; Node v22.16.0 is present; git ls-remote failed DNS for github.com. No Lean compilation, bridge_discover execution, frontier trace or axiom audit took place. The previous source remains unchanged. Candidate handwritten Lean and unexecuted probes are not certified. No numbered closure; main and counter untouched.

### Replay

The theorem order is recovery_from_two_tests → uniform_thinning → compact_trace_neighbour / finite_trace_cover → closed_trace_recovers → label_first_pair → consonant_label_first → label_first_detector. There are 12 requested axiom reports, not 12 certified declarations.

In the configured research checkout:

    bash research/P76MetricPaths/check-local-recovery.sh
    bash research/P76MetricPaths/check-label-first.sh

In the separate detector checkout at 16f177aeb6c95e46960547de080a3ec3c0bcb098, with the pinned Mathlib cache:

    node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/research/P76MetricPaths/LabelFirstProbe.lean

The three probes ask for compact closure-trace control, closedness of the escape image, and disjointness of L from the closure of the escape image. The direct candidate has no detector tactic. Its axiom allowlist is propext, Classical.choice, Quot.sound. Neither replay nor detector has been executed successfully.
