# Round 15 — Rootless isometries arbitrarily close to the identity

Luis Noguera research programme, 2026-12-15. Base main 05a9bcda0a9becba2987b4e1cbc088eb1ba08509. No global ranking or recalculation. Chapter 44, Question 10, marginal m1008, printed p.439, draft PDF p.449, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=449 ; original page visually checked. The round-14 construction gives small isometries but does not guarantee that any specified element lies on a one-parameter subgroup. Here we supply the stronger negative answer by simultaneously preserving a small displacement bound and a recognizable infinite orbit. This is a written project adaptation of Julien Melleray's orbit-amalgam proof of nondivisibility (Some geometric and dynamical properties of the Urysohn space, Topology Appl. 155 (2008), 1531–1560, Theorem 5.3 and its bounded-space remark, https://math.univ-lyon1.fr/~melleray/NoteBeerSheva3.pdf), together with the round-14 finite Katětov profiles. Melleray's text was retrieved, although screenshot requests for that source failed. His ordinary free amalgam gives a root obstruction but does not by itself retain an arbitrarily small single-step displacement. The extra horizontal edges and the two simultaneous invariants below address that difference. No claim of historical priority or new Lean certification.

## Theorem

For every epsilon>0 there is g in Iso(U_1) with sup_x d(gx,x)<epsilon and such that h^m=g has no solution in Iso(U_1) for any integer m>=2. In particular no uniform identity neighborhood is covered by images of one-parameter subgroups.

## 1. Inductive data

Fix rational 0<r<min(1,epsilon). Let A=Z with all nonzero distances r, and g_0(k)=k+1. Construct increasing countable rational metric spaces X_i of diameter at most 1 containing A, with compatible surjective isometries g_i extending the shift and satisfying, for all x,y in X_i,
    d(g_i x,x) <= r,                                               (D)
    liminf_(|n|→infty) d(g_i^n x,y) >= min(1,r+delta(x)+delta(y)),    (R)
where delta(x)=dist(x,A). The seed X_0=A satisfies both, since for fixed x,y at most one integer n gives x+n=y. Distances to A will not change on old points.

## 2. Extension with horizontal edges

Suppose X=X_i and g=g_i. For each nonempty finite S⊂X and rational u:S→(0,1] satisfying
    |u(s)-u(t)| <= d(s,t) <= u(s)+u(t),
use the clipped finite profile f(x)=min(1,min_(s∈S)(u(s)+d(s,x))). As established in Round 14, this extends u, is 1-Lipschitz, and satisfies d(x,y)<=f(x)+f(y). Treat every choice of finite S,u as a label F; different labels or shifted nodes may have identical profiles but will remain distinct nodes. Add a disjoint copy of Z for each F, with vertices p_(F,j), j∈Z, and profile f_(F,j)(x)=f_F(g^(-j)x).

Form a weighted undirected graph on X and the new nodes. Old pairs carry edge weight d(x,y). A new node p_(F,j) has an edge to every x∈X of weight f_(F,j)(x). Adjacent nodes p_(F,j),p_(F,j+1) have edges of weight r. There are no other edges. Define the extended distance to be the infimum of lengths of finite paths, clipped at 1. Translation of each orbit and g on X is a graph automorphism: all edge weights are preserved, so it gives an onto isometry g' of the new space. The new horizontal edges guarantee (D).

We must show that these shortcuts leave all prescribed distances and the orbit invariant intact. Write f_p for the profile of a new node p. From (D) and the Lipschitz property, for any j,k and x∈X,
    |f_(F,j)(x)-f_(F,k)(x)| <= |j-k|r.
Every path segment between two old vertices x,y with no internal old vertex is either an old edge or uses an interval of one new orbit (possibly with backtracking). In the latter case it costs at least
    f_(F,j)(x)+|j-k|r+f_(F,k)(y)
       >= f_(F,k)(x)+f_(F,k)(y) >= d(x,y).
Thus all paths between old vertices cost at least their old distance, and the original edge attains it. For a path from a new node p to an old point x, its part before the first old point y costs at least f_p(y), by the same horizontal inequality. All further travel costs at least d(y,x). Since f_p is 1-Lipschitz, this is at least f_p(x); the direct edge attains it. Hence the new-old distances are precisely f_p(x).

Between distinct new nodes p=p_(F,j),q=p_(H,k), a path meeting the old space has length at least inf_(x∈X)(f_p(x)+f_q(x)): take the first and last old vertices and use the Lipschitz inequality. Conversely a two-edge path through x achieves f_p(x)+f_q(x). A path avoiding X exists exactly when F=H, and has least length |j-k|r. Consequently
    d'(p,q)=min(1, inf_(x∈X)(f_p(x)+f_q(x)), h(p,q)),
where h=|j-k|r on the same orbit, and +infty on different orbits. A profile has a strictly positive lower bound, min(1,min_s u(s)), so all distinct pairs remain at positive distance, including pairs on the same orbit (their horizontal distance is >=r). The clipped path distance therefore is a metric. Triangle inequality follows from concatenation of paths and the subadditivity of clipping at 1. Its values are rational: if p,q have shifted supports S_p,S_q and values u_p,u_q, then
    min(1, inf_x(f_p(x)+f_q(x)))
      = min(1,min_(s∈S_p,t∈S_q)(u_p(s)+d(s,t)+u_q(t))).
For the lower bound, whenever the sum of profiles is less than 1, choose attaining support points and use the old triangle inequality. For the upper bound, choose x=s for a minimizing support pair, and use f_p(s)=u_p(s) and f_q(s)<=u_q(t)+d(s,t). If either expression is clipped at 1 the same inequalities give equality after clipping. This also proves the old-to-new formula rational directly. The extended space is countable and contains every prescribed rational one-point type over a finite subset of X. Types with a zero value are realized by the corresponding old point, by the triangle inequalities.

## 3. Preservation of the long-time lower bound

For a new point p with finite support S_p, its distance to A is
    delta(p)=min(1,min_(s∈S_p)(u_p(s)+delta(s))).
In particular delta(p)<=u_p(s)+delta(s) for each s. The shifted support of g'^n p is g^n S_p with the same values, and delta is g'-invariant since A is invariant.

For x,y old, (R) holds by induction. For p new and y old, its distance after n iterates is
    min(1,min_(s∈S_p)(u_p(s)+d(g^n s,y))).
By (R) on old pairs and finiteness of S_p, its liminf is at least min(1,r+delta(p)+delta(y)): for every s,
    min(1,u_p(s)+min(1,r+delta(s)+delta(y)))
       =min(1,r+u_p(s)+delta(s)+delta(y))
       >=min(1,r+delta(p)+delta(y)).
For x old and q new the same argument uses invariance of distance under g'^(-n) and the already proved case.

For p,q both new, the old-space contribution to d'(g'^n p,q) is the clipped minimum of the finite list
    u_p(s)+d(g^n s,t)+u_q(t), s∈S_p,t∈S_q.
Exactly the same finite-minimum argument gives liminf at least min(1,r+delta(p)+delta(q)). The possible extra horizontal contribution on the same orbit is |j+n-k|r, which tends to infinity as |n|→infty; after clipping it is eventually 1. It does not weaken the liminf bound. This proves (R) at the new stage. Both invariants are established without assuming that the ordinary unmodified Katětov sup metric preserves the special orbit.

## 4. The completion really is U_1

Repeat the construction at countably many stages, using all finite rational profiles at each stage. Their union X_infty is a countable rational metric space of diameter <=1 with the exact rational one-point extension property. Its completion Z has the exact real one-point extension property, as follows.

Given a valid real distance type over distinct a_1,...,a_k∈Z, approximate the a_i by distinct b_i in X_infty to within eta. Extend the given real type to a clipped Katětov profile over Z using the formula in Section 2. Its values at the b_i differ from the desired values by at most eta. Choose an integer M with all the finitely many rational distances d(b_i,b_j) multiples of 1/M and 1/M<eta. Round each profile value upward to a multiple of 1/M, replacing zero by 1/M. The rounded values lie in (0,1]; their sums do not decrease, and their differences still satisfy the Lipschitz inequalities because the distance bounds are multiples of the rounding grid (taking max with 1/M cannot increase differences). This rational type is realized exactly in X_infty. The resulting distances to the a_i approximate the prescribed real ones to within 3eta. Thus there is approximate realization to arbitrary accuracy.

For completeness, exact realization follows by the correction scheme of Round 14. A type having a zero value is already realized. Otherwise start with a point z_0 whose maximal error e_0 is positive and smaller than half the least prescribed distance and 1/2 (or stop if error zero). Given z_n with error e_n>0, prescribe the additional distance e_n from z_n to a new point together with the original distances r_i to a_i. These prescriptions satisfy all triangle inequalities: |d(z_n,a_i)-r_i|<=e_n and e_n<=d(z_n,a_i)+r_i. The latter follows from e_n<min_i r_i/2. The approximate extension property gives z_(n+1) with error e_(n+1)<=e_n/2 and d(z_(n+1),z_n)<=3e_n/2. The sum of these bounds is finite, so the limit in the completion realizes the type. The extra point z_n is distinct from all a_i by the small error assumption. The completion is separable, complete and has diameter 1, and the usual finite-type back-and-forth characterizes it as U_1. We credit Katětov's construction and the classical Urysohn characterization. No assertion that a mere arbitrary metric completion has this property.

The compatible isometries and their inverses extend to Z. Condition (D) holds by continuity. For (R), replacing x,y by nearby x',y' in the dense union changes every term d(g^n x,y) by at most d(x,x')+d(y,y'), uniformly in n, so the liminf bound passes to all pairs in the completion by continuity of distance to A. A itself is complete in its r-equilateral metric and hence closed in Z. The sup displacement is exactly r by the seed shift. Conjugate by an isometry Z→U_1.

## 5. Recover the seed and exclude every root

Inside the completion,
    A = {x : liminf_(|n|→infty) d(g^n x,x) = r}.
For x∈A, every n≠0 yields distance r. For x∉A, closedness gives delta(x)>0, and (R) gives a strictly larger lower bound min(1,r+2delta(x))>r.

Every h commuting with g preserves this description, since
    d(g^n h(x),h(x))=d(hg^n x,hx)=d(g^n x,x).
Thus h and its inverse preserve A. On A it must commute with k↦k+1, hence acts by k↦k+c for one integer c. If h^m=g, commutation holds automatically and restriction to A gives mc=1, impossible for m>=2. An element in the image of a homomorphism phi:R→Iso(U_1), continuous or not, necessarily has an m-th root: phi(t)=phi(t/m)^m. Therefore g cannot belong to any one-parameter subgroup. As r can be arbitrarily small, this refutes the exact m1008 statement. In fact restriction to A defines a continuous epimorphism C_Iso(U_1)(g)→Z (the target discrete), sending g to 1; continuity follows from evaluation at 0∈A and the isolated r-separated points of A. This additionally excludes g from any connected subgroup of its centralizer.

The difference from m1004 is important: the latter is the published general nondivisibility theorem already present in the ledger; mere nondivisibility does not imply failure of a uniform neighborhood of divisible elements. The new construction supplies a rootless element in every positive uniform ball. No duplicate or reclassification of m1004. Together with m1007, m1009 and m1010 this completes the four uniform Urysohn questions in the written project index.

## 6. Other routes and verification

m1027/m1028 request concrete realizations of U and the integer-distance 3-Urysohn space. Ordinary iterative Katětov realization is already a classical construction; simply rewriting the same extension procedure as a list of finite tables does not supply an unambiguously new concrete model of the kind sought by the authors. No closure claimed. m1035: the finite-rank Gram method of m839 extends to continuous positive-definite functions and GNS representations, but the classical separation-by-positive-definite-functions criterion is explicitly regarded as insufficient for Shtern's intrinsic characterization (Pestov, Topological groups: where to from here?, https://arxiv.org/abs/math/9910144). No closure. m1468 (open/zero-set universal with a hereditary Lindelof gap): the discrete-carrier route fails. If X is discrete, choose parameters y_x whose universal open sections are exactly {x}. For each x the corresponding open vertical section meets {y_z:z∈X} in exactly y_x, so Y contains a discrete subspace of size |X| and hL(Y)>=hL(X). Zero-set universals also yield open universals by taking complements. A nondiscrete carrier is necessary. This is not a general answer. The prior direct literature leads for SU(infinity) and automatic continuity are not promoted as new project proofs.

Written proof: all metric extension, invariant, completion and no-root arguments above. Code: round15_checks.mjs uses finite cyclic substitutes for Z, explicitly checking the capped path metric with Floyd–Warshall against the predicted distance formula, and checks one-step displacement. 12 seed tables, 6,449 admissible finite profiles, 5,339 graphs with two sampled profile orbits, 800,316 distance comparisons and 64,056 displacement checks, zero failures. Finite cyclic tests cannot certify the infinite asymptotic estimate or Urysohn completion; these are proved separately in writing. Lean: no new run or independent audit. Only m1008 registered. Prior closed marginals and all unchanged candidate scores remain untouched.
