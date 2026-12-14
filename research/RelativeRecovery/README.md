# Relative recovery and convex-fibre deformations — research checkpoint

Luis Noguera research program, 2026-12-14. Base c8248c347d3dc2232dfb1718294af45442b6bc24. No inventory promotion in this checkpoint; book-level mathematical proofs below are written; six local Lean declarations passed compilation and the axiom allowlist, but the combined workflow did not pass.

## 1. Common relative test

Reuse [the existing finite-table recovery](../FiniteTables/README.md) and its [Lean source](../FiniteTables/Recovery.lean), audit [49218596440](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440). This specialization is not a second proof of the diagonal lemma.

Let M be nonempty compact metric, A a nonempty closed subset, I=[0,1], and R a closed subset of M x I x M specifying allowed tracks. Equip products with the maximum metric. At resolution eta_n=2^(-n), choose an eta_n-net A_n in A, an eta_n-net E_n in M containing A_n, and an eta_n-net T_n in I containing 0,1. Fix positive integer controls b_k once. For every cutoff j require some n>=j and a table u:E_n x T_n -> E_n, with:
* all pairs of input rows at distance <1/b_k have output distance <=1/k, for k<=j;
* d(u(x,0),x)<=eta_n, d(u(x,1),A)<=eta_n for x in E_n;
* d(u(a,t),a)<=eta_n for a in A_n and t in T_n;
* dist((x,t,u(x,t)),R)<=eta_n for every row.

Distance to the empty set is interpreted as infinity. The test is equivalent to a strong deformation retraction onto A whose graph lies in R. Necessity: round a genuine homotopy to E_n; all side errors <=eta_n, and by uniform continuity choose b_k so input distance <1/b_k gives output distance <1/(2k) before rounding. For each fixed j take n sufficiently large that 2eta_n<=1/(2k) for every k<=j. Sufficiency: select successful n tending to infinity, apply recoverTable and recoverControl on a fixed countable dense list in M x I, and extend by uniform continuity (complete target M). The existing recoverRows lemma makes the resulting H independent of approximating rows, including marked rows from A_n and endpoint rows. For any (x,t) use rows tending to (x,t); closed R and the vanishing residual give (x,t,H(x,t)) in R. Endpoint residuals give H(x,0)=x and H(x,1) in A; marked rows give H(a,t)=a. Thus H(-,1) is a retraction. No compatibility of distinct tables is assumed. The cutoff formulation also yields the literal all-scales common control on the selected sequence: for each k there are only finitely many earlier successful tables with cutoff below k. Increase b_k, once for that k, so 1/b_k is no greater than the smallest positive input distance in these finitely many finite tables (ignore tables with only one distinct input). On those tables the implication can then compare only identical inputs, while on later tables the strengthened control follows from the original one. Thus one fixed sequence of controls works for all selected tables. If R is defined by q(x)=q(y) for a continuous q to a Hausdorff space, this gives a fibre-preserving deformation. When testing a concrete finite model the distances to R must be supplied by the original data or a certified approximation, not by a quantifier over homotopies.

## 2. Constructive convex-fibre lemma

Let B be compact metric, V a real normed space, and M a compact subset of B x V. Suppose each fibre M_b is nonempty and convex. A continuous section s(b)=(b,v_b) gives the strong fibre-preserving deformation
H((b,v),t)=(b,(1-t)v+t v_b).
Continuity follows from the vector operations, convexity gives admissibility, and the three boundary identities hold exactly. One can recover s from finite tables B_n -> M_n (nets of B and M) with the same common modulus and residual d_B(q(u(b)),b) <= omega_q(eta_n), where q is projection and omega_q is its uniform modulus. Necessity by rounding and cutoff scheduling; sufficiency by the preceding audited recovery on dense rows and continuity of q, giving q(s(b))=b. For an already explicit section no new compactness argument is needed. This is a constructive sufficient mechanism, not an assertion that every retraction is of this type.

## 2a. Common controlled stopping theorem (used in both book answers)

Let M be compact metric, A a nonempty closed subset, and G:M x [0,1] -> M continuous with G(x,0)=x. Suppose c:M->[0,1] is continuous, c(a)=0 for a in A, and G(x,c(x)) belongs to A for all x. Then
    F(x,t)=G(x,t c(x))
is a strong deformation onto A. The three identities follow by substitution. This is a constructive companion to the finite relative recovery theorem in Section 1: the map has a single global continuity modulus by compactness, so rounding F satisfies all relative table constraints, and the converse recovers F with those identities. The substantive work is to construct a continuous cost and a controlled track, not to postulate F.

There is an effective mathematical way to get the continuous cost (not a finite decision algorithm): for compact admissible sets P(x) in M, a closed graph and the moving-point lower approximation property (for each x_n->x and each y in P(x), some y_n in P(x_n) tends to y) give a Hausdorff-continuous family. For any continuous cost ell(x,y), its minimum over P(x) is continuous: upper limit by approximating a minimizer, lower limit by compactness of chosen minimizers and closed graph. If the cost is zero at target points, the stopping theorem applies when G reaches a target at the resulting cost. This moving-constraint argument is used explicitly in m802 and in the singleton target fibres of m621.

For Section 3, normalize the complex norm of the difference between v and v_b by 4. Put c(b,v)=|v-v_b|/4 in [0,1], and, for c>0, G((b,v),s)=(b,v+min(1,s/c)(v_b-v)); for c=0 put G((b,v),s)=(b,v). This is continuous at c=0 since the movement has norm at most 4c, uniformly in s; elsewhere it is continuous by the formula. The cost is the minimum over the unique section point in the fibre. G(x,c(x)) is exactly that point. The stopping formula simplifies to the affine interpolation of Section 3, including when c=0.

## 3. m621 — full written negative answer, formal audit pending

Chapter 32, Problem 50, [draft p.299](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=299): does the image of x -> {p,x} being a deformation retract of F_2(X) force X contractible?

Take X=S^1 in C, p in S^1. The quotient of S^1 x S^1 by the transposition is F_2(S^1) via the unordered-pair map (singletons correspond to repeated roots); the map is continuous and induces a homeomorphism by compactness and Hausdorffness. Define J({z,w})=(zw,z+w), interpreting w=z for singletons. It is continuous by the quotient and injective because the unordered roots of T^2-(z+w)T+zw determine the pair. Hence J is a homeomorphism onto its compact image M in S^1 x C.

For v in S^1 choose any u with u^2=v. The fibre over v is precisely {u r : -2<=r<=2}. Indeed roots with product v are u exp(i theta), u exp(-i theta), and their sum is 2u cos(theta); conversely every r in [-2,2] occurs. The fibre is convex and independent of the choice of sign of u. The section s(v)=(v,p+v/p) is continuous and its image corresponds exactly to the pairs containing p. Apply Section 2:
J(H({z,w},t))=(zw,(1-t)(z+w)+t(p+zw/p)).
No choice of square root appears in the formula. It fixes the image of x -> {p,x} at every time, is the identity at t=0, and at t=1 returns {p,zw/p}. Thus the image is a strong deformation retract. The circle is not contractible since its fundamental group is Z. This refutes the implication even in its strong version.

Classical antecedent: H. R. Morton, [Symmetric products of the circle (1967)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/symmetric-products-of-the-circle/5A1713AD57F0398EFBCDC904A4D00864). The explicit sum/product argument is written here without claiming historical priority. The cited original question is Pellicer-Covarrubias, Retractions in hyperspaces, Topology Appl. 135 (2004), 277–291; subsequent exact-answer provenance needs further checking. The old Lean audit covers the abstract finite-table subsequence and control only; it does not certify the complex model or circle topology.

## 4. m802 — full written affirmative answer (strong version)

Chapter 37 Q27 [draft p.366](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=366): is A(X), the hyperspace of ample subcontinua of homogeneous metric X, a deformation retract of C(X)? **Yes, even a strong deformation retract, by an inclusion-increasing homotopy.** No use of the AR extension theorem is needed.

For singleton X the claim is immediate. Otherwise take a normalized Whitney map mu:C(X)->[0,1], strictly increasing on proper inclusions. Classical inputs: order arcs between nested subcontinua (Illanes–Nadler, Hyperspaces, Theorem 15.3, also cited in the draft p.296); Effros uniform small-homeomorphism theorem (Chapter 37 section 1, draft p.358); Proposition 3.1(a),(f), draft p.362, giving the nonfilament equivalence and compactness of A(X). The latter is nonempty since X is ample. Filament subcontinua are hereditary under taking subcontinua by definition (a single component of the witnessing neighborhood also contains any connected subset of the original filament continuum). Consequently A(X) is upward closed in C(X). Amplitude is invariant under homeomorphisms of X.

**Continuous minimal ample cost.** For B in C(X) let
    c(B)=min {mu(L)-mu(B): L in A(X), B subset L}.
The family is nonempty (contains X), compact by closed inclusion and compactness of A(X). Hence the minimum exists, lies in [0,1], and is zero precisely when B is ample, by strictness of mu.

Prove continuity using Section 2a. Suppose B_n->B in Hausdorff distance and L is an ample superset of B. Pick b in B and b_n in B_n with b_n->b. Effros gives homeomorphisms h_n with h_n(b)=b_n and sup_x d(h_n(x),x)->0 (select a successively smaller tolerance using the uniform Effros numbers). Then L_n=B_n union h_n(L) is connected since the two members meet at b_n, compact, and ample since it contains h_n(L). Moreover L_n->B union L=L. This gives the moving-point lower approximation of the admissible family; closed inclusion and closed A(X) give the closed graph. Thus the compact minimum theorem proves c continuous, including at all ample B. Explicitly, for the lower bound take a subsequence of minimizing L_n converging in C(X) to an ample superset of B; the upper bound uses L_n constructed from a minimizing L. This removes the earlier stationary-homotopy blocker.

**Continuous truncated expansion.** Define for B in C(X), 0<=s<=1,
    Q(B,s)={L in C(X): B subset L, mu(L)<=mu(B)+s},
    G(B,s)=union Q(B,s).
Q is compact nonempty and its union is compact (projection of closed membership in Q x X), connected since all members contain B. In particular G(B,s) is a subcontinuum and is increasing in s. G(B,0)=B by strictness.

We verify Hausdorff continuity of Q, so the union is continuous. Suppose (B_n,s_n)->(B,s). Its graph is closed by continuity of mu and closed inclusion, yielding the upper Hausdorff estimate via compactness. For lower approximation fix L in Q(B,s). If L=B use L_n=B_n, valid at every level, including s=0. If L strictly contains B, then s>0. Given epsilon>0, use an order arc from B to L to choose L' containing B with d_H(L',L)<epsilon/2 and mu(L')<mu(L). Thus mu(L')<mu(B)+s. Use a small Effros homeomorphism h_n as above to form K_n=B_n union h_n(L'); it is connected, contains B_n, and converges to L'. The strict slack implies mu(K_n)<=mu(B_n)+s_n eventually. Hence d_H(L,Q(B_n,s_n))<epsilon eventually. This for every L gives lower Hausdorff convergence by compactness of Q(B,s): take a finite epsilon-net and use the triangle inequality. Equivalently diagonalize the epsilon choices to get moving approximants. No common choice of h_n for different L is needed. The union map on the hyperspace of compact families is 1-Lipschitz: a point of a member on one side is within the family Hausdorff error (up to arbitrarily small slack) of a point of a member on the other. Therefore G is jointly continuous. Note that mu(G(B,s)) need not be <=mu(B)+s; neither the proof nor the conclusion uses that false assertion.

**Stop at the exact cost.** Let L attain the minimum c(B). Then L in Q(B,c(B)), so G(B,c(B)) contains L and is ample by upward closure. The common controlled stopping theorem yields the explicit homotopy
    F(B,t)=G(B,t c(B)).
It starts at B, ends in A(X), and for B ample has c(B)=0 and stays exactly B at every time. All tracks are inclusion-increasing. This is the strong deformation retraction asked for, without adding local connectedness or assuming the ambient hyperspace is an ANR. In particular, compactness of C(X) x I supplies the common continuity modulus for Section 1; the relation R(B,t,L) given by B subset L is closed, so the same relative table mechanism recovers these inclusion constraints.

The argument in fact works for any nonempty closed, upward-closed, homeomorphism-invariant family of subcontinua of a homogeneous metric continuum. The book application uses its actual A(X), not a replacement family.

Credit: Effros (1965); the chapter's cited [21] for Proposition 3.1; classical Whitney maps and order arcs as above. The new contribution in this checkpoint is the explicit minimum-increment stopping construction and its moving-constraint proof, not the classical inputs. No priority claim; further literature and independent mathematical audit are needed. The proof is complete in writing but not yet certified end-to-end in Lean.

## 4a. Explicit finite reconstruction for m802

This section makes the moving constraints concrete. It does not assume that a candidate finite table is continuous, nor does it hide a global homotopy inside an admissibility definition.

Scale the original compact metric to diameter <=1. Let E_n be finite eta_n-nets, eta_n=2^(-n). Let C_n be the nonempty subsets U of E_n whose graph with edges of length <=3eta_n is connected. The finite-graph lemma in [FiniteTables](../FiniteTables/README.md) proves Hausdorff convergence of these families to C(X) inside the compact hyperspace of nonempty compact subsets. Each actual continuum is within eta_n of a member of C_n (take nodes within eta_n of it). Write alpha_n=sup_{U in C_n} dist_H(U,C(X)); alpha_n->0. This last quantity is used only to prove that sufficiently fine trials exist, not as an oracle or a finite-test predicate.

For finite sets U,V put ex(U,V)=max_{u in U} min_{v in V} d(u,v). Thus ex=0 is exact inclusion, and ex is continuous for Hausdorff distance in both arguments. Use a dense sequence (p_i) in X and the explicit Whitney function
    mu(K)=sum_{i>=1} 2^(-i)(max_{x in K} d(x,p_i)-min_{x in K} d(x,p_i)).
It lies in [0,1], is 2-Lipschitz for Hausdorff distance and strictly increases under proper inclusion: choose a dense-sequence point sufficiently close to a new point outside the smaller compactum, so one minimum strictly decreases while no range decreases. Truncate at n to obtain mu_n; the uniform tail bound is eta_n. Normalizing to mu(X)=1 is unnecessary for this construction or for Section 4.

### Finite amplitude constraints

Choose positive rational margins delta_k once, for every k>=1. They can be chosen uniformly over A(X): for each ample K choose a continuum L with a neighborhood of K inside L and d_H(L,K)<1/(4k). Both a smaller neighborhood margin and the outer bound <1/(2k) survive for all sufficiently close K'. Compactness of A(X) gives a finite cover and a common delta_k>0 with N_{2delta_k}(K') contained in such an L, and L contained in N_{1/(2k)}(K').

At cutoff j let A_{j,n} consist of U in C_n such that for each k<=j there is V in C_n with
    {v in E_n : d(v,U)<=delta_k} subset V
    and ex(V,U)<=1/k.
These are explicit finite incidence and metric inequalities. For each fixed j, sufficiently fine n approximate every actual ample K by a passing U within eta_n: use node approximations to K and the above witnesses L; the inner margin absorbs eta_n and the outer bound absorbs 2eta_n. Conversely, if j->infty, n->infty and passing U converge to K, then K is a continuum. For each fixed k extract a convergent sequence of its V-witnesses, yielding a continuum L_k. For every x with d(x,K)<delta_k, nodes tending to x eventually satisfy the inner test and hence x belongs to L_k. The outer test gives ex(L_k,K)<=1/k. This proves K ample by its original definition. Compactness now gives convergence of A_{j,n} to A(X) along sufficiently fine scheduled trials: the lower bound is uniform by the construction and the upper bound by contradiction and subsequences. No map or retraction occurs in the finite amplitude constraints.

### Finite cost and expansion

Set tau_j=1/j. Choose n sufficiently large relative to j that all the preceding lower approximations hold, and alpha_n,eta_n<=tau_j/20. Such levels exist for each j. For U in C_n define
    P_hat(U)={V in A_{j,n}: ex(U,V)<=tau_j},
    c_hat(U)=max(0,min_{V in P_hat(U)} (mu_n(V)-mu_n(U))),
    Q_hat(U,s)={V in C_n: ex(U,V)<=tau_j, mu_n(V)<=mu_n(U)+s+tau_j}.
Both candidate families are nonempty: E_n itself passes the amplitude tests and covers U; U belongs to Q_hat(U,s) for s>=0. Given a finite time mesh T_n, form W_raw(U,t)=union Q_hat(U,t*c_hat(U)) and choose W(U,t) in C_n minimizing the Hausdorff distance to W_raw (ties arbitrary).

For any moving rows U_j->B along this schedule, choose actual continua B'_j at distance <=alpha_n; B'_j->B. A minimizing ample superset of B'_j can be approximated by a passing V within eta_n. The relaxed inclusion test absorbs alpha_n+eta_n, giving limsup c_hat<=c(B) by continuity of c. Conversely finite minimizers have subsequential compact limits which are ample, contain B and give the opposite bound. Thus c_hat(U_j)->c(B), including when B is ample.

For moving s_j->s, the families Q_hat(U_j,s_j) converge to Q(B,s). For the upper limit use compactness, ex->0 and the vanishing Whitney residual. For the lower limit use the joint Hausdorff continuity of Q from Section 4 to approximate L in Q(B,s) by L'_j in Q(B'_j,s_j), and approximate L'_j by a graph candidate V within eta_n. The inequality slack absorbs the error in ex and in mu_n: the latter is at most 2(alpha_n+eta_n)+2eta_n<tau_j. Compactness gives uniformity over the target family. The union estimate and the nearest-graph rounding now show
    U_j->B, t_j->t  implies W(U_j,t_j)->F(B,t).
Compactness also gives uniform convergence over input rows relative to the closest exact continua: otherwise take a subsequence of counterexample rows, contradict the moving-row result and continuity of F.

For each accuracy cutoff m take j,n sufficiently far along this schedule that the uniform approximation errors, including the Hausdorff errors of the sampled families, are small enough for k<=m. The exact F is uniformly continuous on compact C(X)xI: choose one integer b_k so distances below 3/b_k imply output distance <1/(3k). Absorb input and output errors with the scheduling rule (as in Section 1). This yields actual finite tables W satisfying the common modulus for every k<=m, and endpoint, stationary-on-A_{j,n}, inclusion, and final-distance-to-A_{j,n} residuals <=1/m. The table tests use finite Hausdorff distances/excesses and the above finite incidence tests only. The moving rows theorem recovers the exact identities in the limit even when approximate rows lie outside C(X). No finite decision bound on j or n is asserted.

The same relative test applies to m621 using the explicit sum/product model, finite angular nets and the closed equality of products; rounding the explicit stopped interpolation gives the common modulus and vanishing boundary/track errors. It does not require the finite root pairs or tables to agree across scales.

## 5. Historical m622 and m623 references (superseded by main's project proofs)

Chapter 32 Problems 51–52 [draft p.299](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=299). Write K(X)={C(p,X): p in X}. Pellicer-Covarrubias, [The hyperspaces K(X), Rocky Mountain J. Math. 35 (2005)](https://doi.org/10.1216/rmjm/1181069752), Lemma 4.7, shows K(X) compact iff X is homeomorphic to K(X), equivalently X has Kelley property. Corollary 5.2 gives this homeomorphism for a locally connected continuum. For a finite connected graph G (including a simple triod), K(G) is compact and homeomorphic to G. If K(X) is homeomorphic to K(G), it is compact, hence X is homeomorphic to K(X) and to G. No counterexample exists, so the conditional indecomposability follow-up is vacuous. Both answers are direct consequences of published results; no project priority or new formal certificate.

## 6. Other blocked candidates

m599, Chapter 32 Problem 28: a sufficient transfer is the existence of continuous r_n:2^X -> F_n(X) uniformly close to the identity (with n tending to infinity); any selfmap f of 2^X then gives r_n composed with f restricted to F_n(X), with a fixed point A_n by the hypothesis. Compactness and vanishing distance from A_n to f(A_n) give a fixed point of f. The hypothesis of the book does not supply such maps. Mere Hausdorff density of F_n(X) is not enough to produce continuous r_n. Do not count.

m586: the draft's preceding claim about simple n-ods contradicts the source's sign. Charatonik, Selected Problems in Continuum Theory, Topology Proceedings 27 (2003), [statement (3.44) and Question 3.47](https://topology.nipissingu.ca/tp/reprints/v27/tp27107.pdf#page=20), says simple n-ods admit open means. Do not use the apparent draft typo to claim a negative answer for trees. No closure.

## Verification boundary

Two written exact project candidates (m621 and m802, both strong deformation statements); two literature-only exact decisions (m622,m623); m599 and m586 remain open here. The relative recovery and controlled stopping lemmas are written extensions/specializations, not yet end-to-end Lean declarations. [RelativeCore.lean](RelativeCore.lean) has six independently compiled declarations: relativeResidual, intervalInterpolation, interpolationBoundary, movingMinimum, stopContinuous and stopBoundary. The [final audit 49221219026](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49221219026) at f77ce70e5e939de50546e4967e8c34805b32059d passed its direct replay job (151423055079), with warnings treated as errors and the axiom allowlist checked for all six. Its detector job failed: bridge_discover abstained on the distance-limit inequality (Filter.NeBot inference). The previous explicit-hypothesis attempt also abstained; no discovered term exists to independently replay. This does not invalidate the compiled direct proofs, but the overall workflow is red. The circle model, Effros/Whitney hyperspace constructions and external implications are written, not fully formalized. Under the conservative publication gate, neither project candidate is promoted; both external decisions remain documented in the research branch pending inventory integration. No change to README, progress registry, or main. Prior audit is reused at its actual scope only.

## Revalidation at b399ce003625cedeffaab95f77e941934fd27eae

Original statements visually checked at PDF pages 282, 299, 338, 362, 366. m621: the unordered-root quotient is a compact Hausdorff homeomorphism onto the image; for product v the interval fibre contains both the original and marked-pair sums, hence all interpolation values. The noncontractibility of S^1 is classical. m802: Proposition 3.1(a),(f) supplies nonfilament equivalence and compactness, Effros supplies the moving-point approximation, Whitney order arcs supply strict slack. The explicit cost and truncated expansion are valid even at s=0 and B=X. No finite feasibility assumption is used to prove either answer. The controlled stopping identity is common, but constructing the paths is distinct; not a common proof of the other four pilot questions. m622/m623 already in main, not counted.

m559: disk-like alone does not grant a planar embedding or tree-likeness. The known fixed-point theorem for deformations of tree-like continua does not cover the full class. m560: absence of simple closed curves does not grant unique arcwise connectedness of the entire continuum. An arc-component-preserving map need not preserve a compact arc component. Both require excluding positive terminal displacement with a common modulus, not just reformulating it. m714: the Q-point definition yields a nontrivial upper limit of arcs but no proof here that it forces a track to stay stationary under all deformations. m715: pointwise initial points may vary; smooth-fan hereditary contractibility does not supply a single continuous contraction on each arbitrary subcontinuum. A 2018 STDC abstract announces a characterization by pointwise smooth dendroids (https://webhome.auburn.edu/~kuperkm/STDC2018/STDC_Abstract_Booklet.pdf#page=25), but no complete proof recovered here. m713 added as an explicit structural annotation if pending: the quotient by the steadiness kernel requires actual contraction, not just a closed terminal constraint. m716 already recorded, not counted.
