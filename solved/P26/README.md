# P26 — Weak perfection is hereditary in GO-spaces

**Visual proof**

- [m25 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/56cdb5471b65d49c844885f74138968b841286fa/media/proof-series/m25-visual-proof.mp4)

**Status:** complete affirmative proof in the defining convex-basis formulation, verified in Lean. No additional mathematical hypotheses or set-theoretic axioms beyond classical logic. independent mathematical review remain unverified.

## Original question

Bennett–Lutzer, *Selected ordered space problems*, Chapter 1 of *Open Problems in Topology II* (2007), Question 17, printed p. 6, marginal number 26: does every subspace of a weakly perfect GO-space inherit weak perfection? [Publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf). Bennett–Hosobuchi–Lutzer, *Weakly Perfect Generalized Ordered Spaces*, Houston J. Math. 26 (2000), 609–626, [paper](https://www.math.wm.edu/~lutzer/papers/wkperfhouston.pdf), explicitly asks the general hereditary question.

A space is weakly perfect when every closed C has an ambient G-delta subset D with closure D=C. A GO-space is a Hausdorff linearly ordered space with a convex open base. Strict rays are open: if x>a, choose a convex open neighborhood of x avoiding a; convexity forces it into (a,infinity), and similarly for left rays. In fact T1 plus the convex-base premise suffices here. The property of having a convex open base is inherited by arbitrary subspaces with the restricted order.

## Dense-test repair lemma

Let Y have a convex open base, open strict rays and G-delta singletons. Suppose C is closed in Y, V_n are decreasing open sets, each V_n meets every nonempty relatively open subset of C, and E=intersection_n V_n is contained in C.

For each n take a maximal pairwise disjoint family M_n of nonempty convex open subsets of V_n that meet C. Zorn's lemma applies because the union of a chain of disjoint families is disjoint. Choose one point d_O in C∩O for every O in M_n. Write D_n for the selected points.

Every subset B of D_n is G-delta in Y: for each carrier O choose a decreasing or arbitrary sequence of open sets with intersection {d_O} if d_O belongs to B, and the empty set otherwise. Intersect all tests with O. Taking their union over O at each fixed level, then intersecting over levels, yields B because the open carriers are disjoint. This is the previously verified disjoint G-delta gluing mechanism.

If a,b are outside V_n and (a,b) meets C, relative density gives a convex open W contained in (a,b)∩V_n meeting C. Maximality supplies O in M_n meeting W. Since O is convex, avoids a and b, and meets (a,b), it lies inside (a,b). Hence D_n meets (a,b).

Put B=union_n D_n and R=E∪B. We have

R = intersection_n [V_n ∪ (B minus V_n)].

For each n, B minus V_n is the union of D_k minus V_n over k<n, since D_k⊆V_k⊆V_n for k≥n. Each summand is G-delta by the subset property above. Finite unions and countable intersections preserve G-delta; hence R is G-delta in all of Y, not merely in C. Also R⊆C.

To show density, take an open O meeting C. If O meets E then O meets R. Otherwise choose a convex open U⊆O meeting C. Every point of U is excluded from some V_n. Pick x in U∩C, then select n with x outside V_n. Relative density produces y in U∩C∩V_n, distinct from x. Choose m excluding y, and use V_max(n,m) to obtain z distinct from both. Sort these three points as a<b<c. Choose t large enough that both a and c are outside V_t. The previous bracketing argument gives D_t∩(a,c) nonempty. Convexity of U then gives O∩R nonempty. Thus closure R=C.

## Application to P26 (and stronger embedding theorem)

Let f:Y→X be an embedding, X weakly perfect and T1, Y a GO-space. Fix C closed in Y and put K=closure_X f[C]. By weak perfection choose an ambient G-delta D with closure_X D=K. Write D as an intersection of decreasing open W_n in X, and put V_n=f^{-1}(W_n).

The intersection E of the V_n lies in C since f^{-1}(K)=C. Each V_n is relatively dense on C: if O is open in Y and meets C, write O=f^{-1}(P) for P open in X. Since f[C] lies in closure D, P meets D, say at d. Because d∈W_n∩closure f[C], the open set P∩W_n meets f[C]. Its inverse image meets C∩O∩V_n.

Weak perfection in a T1 space makes every singleton G-delta (apply it to the closed singleton); singleton tests pull back via the embedding. Therefore the dense-test repair lemma applies and supplies R G-delta in Y with closure R=C. Since C was arbitrary, Y is weakly perfect.

Taking f to be the inclusion of any subspace of a weakly perfect GO-space proves P26 affirmatively. The stronger theorem only needs the target of the embedding to be weakly perfect T1, not ordered.

## Formal verification

[RelationalCertificates.lean](../derived/RelationalCertificates/RelationalCertificates.lean), namespace OrderedCategory:

- maximal_disjoint
- disjoint_selection_subsets
- convex_test_sample
- repair_dense_tests
- weakPerfect_ordered_embedding
- convexLocal_subtype
- convexLocal_of_basis
- **P26_hereditary**

[CI 48463471888](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888) completed SUCCESS; job 148869448243. Exact source commit 8b64126374fd7b761df3ce2ac666192bb36d54aa; blob 4463990ac0ac69a381c26104fe30af18b8630e87 archived on main at d953029126f43add23666039fc442bf08a55ae4e. All eight printed axioms are exactly propext, Classical.choice, Quot.sound. No sorryAx. The Lean theorem P26_hereditary proves WeakPerfect S for arbitrary S : Set X from WeakPerfect X, a linear order, T1 topology and the convex open basis axiom. Strict rays, arbitrary subtype inheritance, and the actual embedding transfer are proved, not assumed. No Baire, separability, countable pi-base, compactness or monotone-normality assumption. Standard GO definition supplies the stated premises. No separate formalization of the textbook terminology is necessary.

## Common certificate mechanism

Maximal compatible carriers + ordered bracketing + finite-level exception control. Individual density constraints need not share a point in the subspace. Instead the missing common witness is repaired by a union of disjointly carried point samples whose exceptional traces are finite unions at each test level. This is a concrete new application of the project's framework, not a universal foundational axiom. Independent review should precede a publication claim.
