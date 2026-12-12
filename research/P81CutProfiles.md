# P81: elimination of real-valued labels by rational open cuts

Continuation of P81RectangleTransfers.md. This is a genuinely lattice-level description of the same map-certificate class, not a second solved problem. It removes real functions, arbitrary parameter spaces, and arbitrary real-open range tests from the definition of the map class. Its independent proof also identifies the information it retains. No claim of a classical geometric map characterization.

## 1. Two lattices on the source

Let p:L→X be a continuous surjection. Put
    A_p = {p^{-1}U : U open in X},
    C_p = {D∈A_p : D is clopen in the original topology of L}.
A_p is a frame of subsets of L, identified with O(X) by pullback. C_p is closed under finite unions and intersections (not necessarily complement within A_p; only the original-source complement is open). Do not replace A_p with all saturated source opens unless p is quotient.

A rational cut label a consists of two arrays (U_q(a), V_q(a)) indexed by q∈Q, with entries in A_p, satisfying:
1. U_q decreases and V_q increases with q;
2. U_q = union_{r>q} U_r and V_q = union_{r<q} V_r;
3. union_q U_q = L = union_q V_q;
4. U_q∩V_r=empty if r≤q, and U_q∪V_r=L if q<r.

These are solely set, order, and union tests. No function-space topology and no continuity of a real-valued function appears in the definition.

**Recovery theorem.** Cut labels are in bijection with continuous real functions on X. A function produces U_q=p^{-1}{f>q}, V_q=p^{-1}{f<q}. Conversely for l∈L let alpha(l)=sup{q∈Q:l∈U_q}, regarded as a subset of R. It is nonempty and bounded above by (3)–(4). Monotonicity and roundedness show l∈U_q iff q<alpha(l). To recover the upper cuts, if l∈V_r choose s<r with l∈V_s; disjointness gives alpha(l)≤s<r. Conversely if alpha(l)<r choose rational q strictly between them. Then l∉U_q and the covering equation gives l∈V_r. Because all entries are saturated, alpha is constant on each fiber of p and thus descends to a unique f:X→R. The inverse images of rational rays are exactly the descended opens, giving continuity (rational intervals form a basis). The same proof works on arbitrary X, no separation or quotientness. Empty L and X give a unique empty cut label. The inverse constructions are exact, not merely observational equivalence.

## 2. Eliminate all arbitrary-range rectangles

At a cut label a, for each rational q and each l∈U_q(a), choose a piece D_{q,l,+}∈C_p containing l and contained in U_q(a). Likewise for each l∈V_q(a), choose D_{q,l,-}∈C_p containing l and contained in V_q(a). One simultaneous choice is required; there may be none. Given a family B of cut labels, the center a is admitted by this choice iff for every finite list of the indices (q,l,sign) there is one b∈B such that every chosen D in the list is contained in the corresponding U_q(b) or V_q(b). Empty list requires B nonempty. Write E_cut(B) for the set of centers admitted by at least one such choice.

**Exact step theorem (all continuous surjections).** Under the label bijection, E_cut=E_p of P81RectangleTransfers.md, not merely containment or equality after saturation.

Forward from E_p: choose the rectangle for each target point x and each rational ray containing f(x), and pull back its selected patch-open. For every l above x this provides a cut piece. A finite list of cut requests pulls back to a finite list of those SAME original rectangle choices, so the common label is preserved.

Reverse: choose a section of p on labels (no continuity claimed). For each original rectangle test (x,W) choose rationals q<f(x)<r with (q,r)⊆W, and let l be the chosen representative of x. The intersection D_{q,l,+}∩D_{r,l,-} belongs to C_p and contains l. It equals p^{-1}V for an open V of X. Thus x∈V, f[V]⊆W, and it is an eligible patch-open. For a finite list of original rectangle tests, use the union of the two cut requests selected for each test. The cut FIP supplies ONE b passing all of them, hence all the reconstructed rectangles. This recovers the same prime parameter witness via P53/P57. Unlike the error-band formulation, the use of two rays and intersection of patches is exact for EVERY p, even if not all opens have clopen preimages. No arbitrary W needs to be part of the source certificate.

## 3. Eliminate arbitrary real-open observer ranges

An observer on A_p is an upward family H of its elements such that whenever a union of elements lies in H, some finite subunion lies in H. A finite interval expression J consists of a finite set of ordered rational pairs (q,r), q<r, and
    e_J(a) = union_{(q,r)∈J} (U_q(a)∩V_r(a)).
This is computed by finite lattice operations. It is the source preimage of f^{-1}(union of the corresponding open intervals).

At a label f passing an ordinary Isbell test (H,W), express W as the union of all bounded rational intervals contained in W. The open inverse images form a union in H. By the finite subunion rule choose a finite subfamily whose union of preimages is already in H. Its finite interval expression J is accepted at f, and any label passing that narrower test passes the original test because J⊆W and H is upward. This also handles empty W (if accepted, H contains the empty element). Conversely every finite interval expression is an ordinary open range. Thus finite observer packets of this restricted kind provide exactly the same separation of label families as in Q_rect.

## 4. The source-lattice class

Define Q_cut to consist of continuous surjections p satisfying the following purely lattice certificate. For EVERY set B of cut labels stable under E_cut and EVERY a outside B, there exist finitely many pairs (H_j,J_j), with H_j an observer on A_p and J_j a finite rational interval expression, such that
    e_{J_j}(a)∈H_j for all j,
    and for every b∈B there exists j with e_{J_j}(b)∉H_j.
All quantifiers are over sets, rational numbers, clopen pieces and unions; the common label and the same choices remain mandatory.

The exact step theorem and observer refinement prove Q_cut=Q_rect as CLASSES OF MAPS, not only equivalence of existence. Hence by the two directions already proved for Q_rect, for arbitrary topological X,
    X is real-concordant iff there exists p:L→X in Q_cut with L regular locally compact.
A discrete source works in the necessary direction because C_p=A_p. Its pieces carry the entire compatible cut choice at once; the recovered jointly continuous family lives on the prime parameter times X, not merely on the discrete source. In the sufficient direction E_cut is sound for the actual rectangular step, so stability of the greatest-splitting closed sets and finite observer separation give Isbell closedness. Saturation, not one-step idempotence, completes the argument. The class remains map-sensitive (usual identity R fails, discrete identity R succeeds).

This is a stronger certificate formulation than merely naming equality of two topologies: no functions or function-space topologies are present in its map test, range choices reduce to a countable rational grammar, and the finite incidence relation is exact at the first-step level. Its residual scope objection is explicit: the full pulled-back open frame is still retained, and all stable cut families are tested. It does not supply an independent geometric characterization by familiar quotient or covering properties or an effective decision procedure on infinite frames. We therefore call it a literal full-scope lattice/certificate solution candidate, not a settled classical-map classification. The separate reflection obstruction is genuinely structural and rules out compact-parameter-only reductions even with quotientness, compact covering, and equality of the two other function-space topologies.

## 5. Formal boundary

P81RectangleTransfers.lean attempts the full topology iff for Q_rect. P81CutCore.lean separately attempts reconstruction of a real function from rational lower and upper cuts and finite observer range refinement; the equivalence of Q_cut and Q_rect, the arbitrary-parameter reflection theorem and connector construction are written proofs. Count only exact passing audit reports. No main/counter change.

## 6. Exact evidence and additional map restrictions

The rational-cut reconstruction and finite-range-refinement module was verified on b7126332f74b14d4a145c36f04c71e1ba325eda6, [49034608821 SUCCESS](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49034608821), job 150826381274, blob 051f87a97d15cc66cb04bd4d111a150713810940. Nine named reports standard axioms only, warnings as errors, no sorryAx. On the same run all 18 rectangle declarations passed, including the integrated book-level iff; rectangle blob 9ac9d46f3e24e493a6f01395de263785a35cb4f3. The written equivalence Q_cut=Q_rect is not claimed as an additional integrated Lean theorem. See P81RectangleTransfers.md sections 8–9 for exact logs, the necessary cozero patch-basis theorem, structural characterization on cozero-based destinations, precomposition stability, and the separation from the P80 class using published examples. This documentation commit preserves both audited blobs.
