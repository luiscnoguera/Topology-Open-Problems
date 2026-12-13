# P84: priority strata, countable budgets, and a Baire obstruction

**Status:** partial ZFC results; unrestricted P84 remains open in this work.
**Base:** 85451d142e16d85f2cacd04d5010a278a0f242b6 (verified tip of research-p84-staged-fibers).
**Scope:** Chapter 4, Problem 3, printed p. 25, draft marginal 83. No changes to main, solved count, or detector.

## 1. Priority-stratum compression theorem

Let f:M→Y be a continuous closed surjection from an ultrametric space onto a Hausdorff space, with sigma-compact fibers F_y. Suppose there are closed subsets A_n of M, n≥1, such that

(P1) A_n ∩ F_y is compact for every n and y;
(P2) F_y minus the union of all A_n is countable for every y.

Then f has a perfect factor q:M→Q onto a metrizable space Q, with f=g∘q and g continuous, closed, onto and countable-to-one. No separability of M, G-delta hull of exceptional labels, or transitivity of full-fiber contact is assumed.

**Proof.** Replace the ultrametric by its minimum with 1. Write E_n=union of A_i for i<n. For each n, partition M\E_n into clopen balls U by stopping at the first level of the nested dyadic ball partitions with diameter bound at most 2^(-n) and strictly less than d(x,E_n)/2. For E_n empty omit the second condition. More precisely, use balls defined by d<2^(-k), k≥n; at each x choose the least k satisfying 2^(-k)<d(x,E_n)/2 (if E_n is nonempty). All points of a selected ball have equal distance to E_n by the ultrametric inequality; minimality and nesting make the selected balls disjoint. Each ball is clopen in M, disjoint from E_n, and has diameter at most 2^(-n). If x belongs to it, its diameter is less than d(x,E_n)/2 when E_n is nonempty.

Declare the nonempty sets
    P(n,U,y)=A_n ∩ U ∩ F_y
to be classes. Declare every point outside the union of the A_n to be a singleton class. This is a partition: the stage of a point in the union is its first membership index. Classes are compact by (P1), since U is closed. For each fixed n and y the clopen balls that meet A_n∩F_y form a disjoint relatively open family in a compact metric space, hence are at most countable (use its countable base). Taking the countable union over stages and adding the countable residual from (P2) proves the budget. In particular an uncountable compact fiber cannot acquire a Cantor set of infinite codes: every nonsingleton class has one finite priority index; every residual point was explicitly budgeted.

For closedness, let H⊂M be closed and x_j→x with x_j in the saturation of H. Choose v_j∈H in the class of x_j. If infinitely many x_j are in residual singleton classes, pass to those indices, giving x∈H. Otherwise write n_j for their priority indices. If these indices are unbounded, choose a subsequence tending to infinity. Then d(x_j,v_j)≤2^(-n_j)→0 and x∈H. In the remaining case a single n occurs infinitely often; retain that subsequence. Since A_n is closed, x∈A_n. If x∈E_n, the bound d(x_j,v_j)<d(x_j,E_n)/2≤d(x_j,x)/2 again gives x∈H. If x∉E_n, let U be the unique clopen ball of stage n containing x. Eventually x_j∈U, hence v_j∈U. The set H∩A_n∩U is closed in M. Its f-image is closed in Y and contains f(x_j) on a tail; by continuity it contains f(x). Choose v∈H∩A_n∩U with f(v)=f(x). Both x and v have priority n and belong to the same P(n,U,f(x)). Thus x is in the saturation of H.

All closed saturations are closed in the metric source. The quotient map q is closed and continuous, with compact fibers. Its quotient space is Hausdorff: separate two compact classes by disjoint open sets and shrink to saturated open neighborhoods by closedness of q. The perfect-image metrization theorem gives metrizability of Q. The induced g is continuous by the quotient property, onto, and closed since for closed B⊂Q, g(B)=f(q^(-1)(B)). The budget above proves countable-to-one. This is the original conclusion under (P1)-(P2). In particular the argument also proves containment of all cross-fiber Hausdorff limits: two convergent lifts from the same class have the same q-image at the limit because Q is Hausdorff. No equality with a separately retained limit packet is required. □

For a general metric source with a full closed sigma-perfect cover (P2 with empty residual), perfect ultrametric precomposition preserves (P1) and the cover. With a merely countable residual, precomposition may enlarge that residual; do not claim automatic preservation of (P2). Apply the theorem after verifying the conditions in the actual source.

### Useful variant

In (P1), instead of compact intersections, each A_n may carry its own continuous closed compact-fiber quotient p_n subordinate to f, with at most countably many p_n-classes per f-fiber. Use p_n-classes intersected with the same clopen balls, rather than A_n∩F_y∩U. Each p_n-class is compact metric, so it meets at most countably many selected balls; countably many p_n-classes give the budget. In the fixed-stage interior case, apply closedness of p_n to H∩A_n∩U inside A_n, and continuity of p_n to x_j→x. All other cases are identical. This patches partial perfect factors without taking their transitive union.

## 2. Adversarial construction: the closed support condition is not automatic

There is a separable ultrametrizable mixed-fiber closed metric presentation with no countable collection of closed supports satisfying (P1)-(P2). Moreover, no perfect metric precomposition of this presentation has such supports. The target itself has a closed countable-to-one presentation, so this is not a counterexample to P84.

Let X=omega^omega with its usual bounded ultrametric, and enumerate a countable clopen cylinder base of nonempty open sets as W_n, n≥1. Recursively choose pairwise disjoint infinite closed discrete sets D_n⊂W_n with diam(D_n)≤2^(-n). For this, the finite union of previous D_i is closed nowhere dense; choose a sufficiently deep subcylinder in W_n disjoint from it, and inside the subcylinder take one sequence with a different next coordinate for each integer, followed by zero tails. This set is closed discrete in X. Every nonempty open set of X contains some D_n.

Let f_0:X→Y identify each D_n to one label and leave all other points alone, with the quotient topology. This is a closed map: for a closed set H and a sequence x_j in its saturation converging to x, take partners v_j∈H in the same class. Singleton classes give the conclusion directly; if the indices of D_n are unbounded pass to indices tending to infinity and use the diameter bound; if one index occurs infinitely often then x belongs to that closed D_n and D_n meets H. The quotient is Hausdorff by normal separation of distinct closed classes and saturated open shrinkage using closedness. The fibers of f_0 are countable.

Let C=2^omega be Cantor space. On X×C define a new partition: over x∈D_n, merge points with the same first n binary coordinates; over x outside D=union D_n, use singleton classes. Denote the quotient q_0:X×C→M. Its classes are compact. It is closed: for convergent first representatives (x_j,c_j) and partners (x_j,c'_j) in a closed H, if singleton classes occur infinitely often the limit belongs to H; if n_j→∞ the vertical distance tends to zero, again giving the limit in H. Otherwise pass to a fixed n; D_n is closed, and compactness of C gives a convergent subsequence of c'_j. Equality of the first n coordinates survives the limit, providing the partner in H. The quotient is Hausdorff and metrizable by the same perfect-image argument, and is separable.

In fact M is ultrametrizable. For an open neighborhood of a class, its inverse image contains a clopen rectangle W×[s] containing that class: for a singleton choose a sufficiently long prefix s, and for a class over D_m take its defining prefix of length m and use compactness of [s] to obtain a horizontal neighborhood W. Shrink the clopen W to avoid all D_n with n<length(s), a finite union of closed sets missing the base point. Then W×[s] is saturated: any class over D_n meeting the rectangle has n≥length(s), so is contained in it. Thus these saturated clopen rectangles supply a clopen basis of M. Since M is separable metrizable, a countable clopen basis exists and gives a compatible ultrametric.

The map f:M→Y defined by f∘q_0=f_0∘pr_X is continuous, onto and closed: pr_X is perfect (C is compact), f_0 is closed, and q_0 is a continuous quotient surjection. For a singleton label of f_0, the f-fiber is homeomorphic to C. For a label of D_n, the f-fiber has exactly 2^n points over each x∈D_n, hence is countable; it is noncompact since it maps continuously onto D_n by the descended horizontal projection. This is already mixed normal form.

**No support sequence.** Suppose A_k⊂M is closed with A_k∩F_y compact for every y. Then q_0^(-1)(A_k) is closed nowhere dense in X×C. Otherwise it contains a nonempty open rectangle U×V. Choose D_n⊂U and c∈V. The closed noncompact set D_n×{c} is contained in the inverse image under the perfect q_0 of A_k∩F_{f_0(D_n)}, a compact set. Contradiction.

For any countable family A_k with (P1), the union of their inverse images is meager. By Kuratowski–Ulam, for comeager many x∈X the vertical section of this union is meager in C. Since D is countable and meager, choose such an x outside D. The complement in its vertical Cantor copy is comeager, hence uncountable by the Baire theorem. The quotient q_0 is one-to-one on that copy, so F_{f_0(x)} minus the union of A_k is uncountable. This contradicts (P2).

**Persistence under perfect precomposition.** If h:N→M is a perfect surjection and the presentation f∘h has closed supports B_k satisfying (P1)-(P2), then h(B_k) are closed in M and
    h(B_k)∩F_y = h(B_k∩(f∘h)^(-1)(y))
is compact. Every point of F_y outside their union has a lift outside the union of B_k; thus the residual is contained in the image of a countable residual and is countable. This would give the forbidden supports in M. □

The target Y is already a countable-to-one closed image via f_0. Indeed this example also has a perfect factor through X, by the horizontal projection descended to M. The obstruction concerns the support strategy, not perfect factorization in general and not the book problem.

## 3. Regression checks

* Adjacent arms: use the compact clopen blocks T_k themselves as the A_k, with empty residual. The priority construction cuts the two copies of each leaf before taking cross-label limits, because distinct blocks are disjoint. The noncompact root is not collapsed into a chain. The earlier unconditional transitivity shortcut still fails.
* Cantor limit packets: the proof of saturation does not assign codes to Hausdorff limits. Only class containment matters. On the previous compact Cantor block plus countably many convergent-sequence blocks, the full closed sigma-perfect cover directly applies.
* Rational vertices: the hypothesis is on closed source strata, not an ambient G-delta hull in Y. The main real copy and the countably many compact lifted arms in the decoration example are a full closed sigma-perfect cover, as is an additional attached compact Cantor fiber. Perfect ultrametric precomposition preserves this full cover. The earlier G-delta hull obstruction remains valid.
* Infinite cuts: each point has one priority index (or belongs to the counted residual); no infinite binary refinement code is formed. Finite-stage limits at an earlier stratum are diagonal because of the distance bound. Unbounded-stage limits are diagonal by the scale bound. The Baire construction proves that an automatic choice of such closed supports cannot be inferred from the original assumptions, even in the separable mixed setting.

## 4. Audit and open bridge

The proof is written in ZFC. The current execution environment had neither lean nor lake on PATH; git ls-remote could not resolve github.com. Repository files and branch head were obtained via the GitHub connector. The detector guide on main specifies detached detector revision 16f177aeb6c95e46960547de080a3ec3c0bcb098. Neither bridge_discover nor --frontier-report nor independent Lean replay was executed. No new declaration is represented as Lean-verified.

Suggested precise Lean targets (not executed):
1. Priority budget: under a countable stage index, countably many classes at each stage over a fiber, and a countable residual, prove the quotient fiber countable using the actual priority class relation.
2. Priority saturation: for an arbitrary closed H, prove sequential closure of its saturation by the three cases (unbounded indices, fixed index at earlier stratum, fixed index in a clopen patch). The last case needs only IsClosedMap f, or IsClosedMap p_n on the partial-factor variant.
3. Combine with the quotient and metrization transfers from P84TransitiveContact.lean without its TransitiveContact premise. For detector input use an independently written target before supplying the proof; replay any term in a separate ordinary file with -DwarningAsError=true and print axioms.

Reproduction commands once a checkout and the Lean toolchain are available:
    git worktree add --detach ../topology-bridge 16f177aeb6c95e46960547de080a3ec3c0bcb098
    cd ../topology-bridge
    lake exe cache get
    lake env lean --version
    node research/BridgeProIntake.mjs --frontier-report PATH_TO_NEW_GOAL.lean
The final command requires authoring the new goal first; it was not run.

**Exact missing bridge:** construct compatible compact-class relations (possibly via partial perfect factors rather than closed perfect supports) with countably many classes on every mixed fiber, without assuming (P1)-(P2) or full-contact transitivity. Section 2 rules out proving (P1)-(P2) as an automatic intermediate assertion, even after perfect precomposition.
