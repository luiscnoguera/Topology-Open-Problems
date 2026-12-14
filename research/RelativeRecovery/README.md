# Relative recovery and convex-fibre deformations — research checkpoint

Luis Noguera research program, 2026-12-14. Base c8248c347d3dc2232dfb1718294af45442b6bc24. No inventory promotion in this checkpoint; mathematical proofs below are written, not new Lean certifications.

## 1. Common relative test

Reuse [the existing finite-table recovery](../FiniteTables/README.md) and its [Lean source](../FiniteTables/Recovery.lean), audit [49218596440](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440). This specialization is not a second proof of the diagonal lemma.

Let M be nonempty compact metric, A a nonempty closed subset, I=[0,1], and R a closed subset of M x I x M specifying allowed tracks. Equip products with the maximum metric. At resolution eta_n=2^(-n), choose an eta_n-net A_n in A, an eta_n-net E_n in M containing A_n, and an eta_n-net T_n in I containing 0,1. Fix positive integer controls b_k once. For every cutoff j require some n>=j and a table u:E_n x T_n -> E_n, with:
* all pairs of input rows at distance <1/b_k have output distance <=1/k, for k<=j;
* d(u(x,0),x)<=eta_n, d(u(x,1),A)<=eta_n for x in E_n;
* d(u(a,t),a)<=eta_n for a in A_n and t in T_n;
* dist((x,t,u(x,t)),R)<=eta_n for every row.

Distance to the empty set is interpreted as infinity. The test is equivalent to a strong deformation retraction onto A whose graph lies in R. Necessity: round a genuine homotopy to E_n; all side errors <=eta_n, and by uniform continuity choose b_k so input distance <1/b_k gives output distance <1/(2k) before rounding. For each fixed j take n sufficiently large that 2eta_n<=1/(2k) for every k<=j. Sufficiency: select successful n tending to infinity, apply recoverTable and recoverControl on a fixed countable dense list in M x I, and extend by uniform continuity (complete target M). The existing recoverRows lemma makes the resulting H independent of approximating rows, including marked rows from A_n and endpoint rows. For any (x,t) use rows tending to (x,t); closed R and the vanishing residual give (x,t,H(x,t)) in R. Endpoint residuals give H(x,0)=x and H(x,1) in A; marked rows give H(a,t)=a. Thus H(-,1) is a retraction. No compatibility of distinct tables is assumed. If R is defined by q(x)=q(y) for a continuous q to a Hausdorff space, this gives a fibre-preserving deformation. When testing a concrete finite model the distances to R must be supplied by the original data or a certified approximation, not by a quantifier over homotopies.

## 2. Constructive convex-fibre lemma

Let B be compact metric, V a real normed space, and M a compact subset of B x V. Suppose each fibre M_b is nonempty and convex. A continuous section s(b)=(b,v_b) gives the strong fibre-preserving deformation
H((b,v),t)=(b,(1-t)v+t v_b).
Continuity follows from the vector operations, convexity gives admissibility, and the three boundary identities hold exactly. One can recover s from finite tables B_n -> M_n (nets of B and M) with the same common modulus and residual d_B(q(u(b)),b) <= omega_q(eta_n), where q is projection and omega_q is its uniform modulus. Necessity by rounding and cutoff scheduling; sufficiency by the preceding audited recovery on dense rows and continuity of q, giving q(s(b))=b. For an already explicit section no new compactness argument is needed. This is a constructive sufficient mechanism, not an assertion that every retraction is of this type.

## 3. m621 — full written negative answer, formal audit pending

Chapter 32, Problem 50, [draft p.299](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=299): does the image of x -> {p,x} being a deformation retract of F_2(X) force X contractible?

Take X=S^1 in C, p in S^1. The quotient of S^1 x S^1 by the transposition is F_2(S^1) via the unordered-pair map (singletons correspond to repeated roots); the map is continuous and induces a homeomorphism by compactness and Hausdorffness. Define J({z,w})=(zw,z+w), interpreting w=z for singletons. It is continuous by the quotient and injective because the unordered roots of T^2-(z+w)T+zw determine the pair. Hence J is a homeomorphism onto its compact image M in S^1 x C.

For v in S^1 choose any u with u^2=v. The fibre over v is precisely {u r : -2<=r<=2}. Indeed roots with product v are u exp(i theta), u exp(-i theta), and their sum is 2u cos(theta); conversely every r in [-2,2] occurs. The fibre is convex and independent of the choice of sign of u. The section s(v)=(v,p+v/p) is continuous and its image corresponds exactly to the pairs containing p. Apply Section 2:
J(H({z,w},t))=(zw,(1-t)(z+w)+t(p+zw/p)).
No choice of square root appears in the formula. It fixes the image of x -> {p,x} at every time, is the identity at t=0, and at t=1 returns {p,zw/p}. Thus the image is a strong deformation retract. The circle is not contractible since its fundamental group is Z. This refutes the implication even in its strong version.

Classical antecedent: H. R. Morton, [Symmetric products of the circle (1967)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/symmetric-products-of-the-circle/5A1713AD57F0398EFBCDC904A4D00864). The explicit sum/product argument is written here without claiming historical priority. The cited original question is Pellicer-Covarrubias, Retractions in hyperspaces, Topology Appl. 135 (2004), 277–291; subsequent exact-answer provenance needs further checking. The old Lean audit covers the abstract finite-table subsequence and control only; it does not certify the complex model or circle topology.

## 4. m802 — partial, do not count

Chapter 37 Q27 [draft p.366](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=366) asks whether the ample-subcontinua hyperspace A(X) is a deformation retract of C(X) for homogeneous X. The book gives A(X) is an AR. Homogeneous metric continua have Kelley property, which implies C(X) contractible (classical Kelley theorem; see Illanes–Nadler, Hyperspaces, and [Application of a Selection Theorem to Hyperspace Contractibility](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/application-of-a-selection-theorem-to-hyperspace-contractibility/E2F45755F5DA3E243F27D4770A48B17E)). Thus the ordinary (not necessarily stationary) deformation retract follows: obtain r:C(X)->A(X) by AR; concatenate a contraction of C(X) to a point and its reverse evaluated at r(A). This joins id to inclusion composed with r. The remaining obligation is the stationary condition H(A,t)=A for ample A if that is the author's convention. Two routes were distinguished: AR alone does not establish a cofibration; a monotone growth contraction to X alone does not show that tracks near ample A remain uniformly close to A. Section 1 isolates the missing common-control relative tables. No full closure or new certification is claimed.

## 5. m622 and m623 — literature-only exact negative answers

Chapter 32 Problems 51–52 [draft p.299](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=299). Write K(X)={C(p,X): p in X}. Pellicer-Covarrubias, [The hyperspaces K(X), Rocky Mountain J. Math. 35 (2005)](https://doi.org/10.1216/rmjm/1181069752), Lemma 4.7, shows K(X) compact iff X is homeomorphic to K(X), equivalently X has Kelley property. Corollary 5.2 gives this homeomorphism for a locally connected continuum. For a finite connected graph G (including a simple triod), K(G) is compact and homeomorphic to G. If K(X) is homeomorphic to K(G), it is compact, hence X is homeomorphic to K(X) and to G. No counterexample exists, so the conditional indecomposability follow-up is vacuous. Both answers are direct consequences of published results; no project priority or new formal certificate.

## 6. Other blocked candidates

m599, Chapter 32 Problem 28: a sufficient transfer is the existence of continuous r_n:2^X -> F_n(X) uniformly close to the identity (with n tending to infinity); any selfmap f of 2^X then gives r_n composed with f restricted to F_n(X), with a fixed point A_n by the hypothesis. Compactness and vanishing distance from A_n to f(A_n) give a fixed point of f. The hypothesis of the book does not supply such maps. Mere Hausdorff density of F_n(X) is not enough to produce continuous r_n. Do not count.

m586: the draft's preceding claim about simple n-ods contradicts the source's sign. Charatonik, Selected Problems in Continuum Theory, Topology Proceedings 27 (2003), [statement (3.44) and Question 3.47](https://topology.nipissingu.ca/tp/reprints/v27/tp27107.pdf#page=20), says simple n-ods admit open means. Do not use the apparent draft typo to claim a negative answer for trees. No closure.

## Verification boundary

One written exact project candidate (m621); two literature-only exact decisions (m622,m623); m802 ordinary answer but strong interpretation not resolved; m599 and m586 remain open here. The relative and convex-fibre lemmas are written extensions/specializations, not newly compiled Lean declarations. No change to README, progress registry, or main. Prior audit is reused at its actual scope only.
