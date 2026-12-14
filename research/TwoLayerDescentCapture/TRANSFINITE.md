# Transfinite finite-capture pruning and further transfers

2026-12-14. Written research; no closure or end-to-end Lean claim for m826/m827. Antecedents: Clementino–Hofmann, [Triquotient maps via ultrafilter convergence](https://sweet.ua.pt/dirk/artigos/2002/triquotient.pdf), §4 (including successor tower compression), Proposition 6.3 and Theorem 6.4 (maximal assignment and triquotience via towers); Michael's triquotient axioms. This note uses only original open sets in the pruning rule; no historical priority claim.

## Fixed-point criterion for triquotient maps

For continuous f:X→Y and K:P(X)→P(Y), let Φ(K)(A) consist of y such that every family V of opens covering A∩f⁻¹(y) has finite F⊆V with y∈int K(∪F). Start with K₀(A)=f[A], take K_{α+1}=Φ(K_α), and take pointwise intersections at limit ordinals.

Φ is order-preserving in K, and its outputs are monotone in A. Φ(K₀)≤K₀ (use the empty cover for an empty partial fiber), so transfinite induction yields a decreasing chain of monotone maps below K₀. Strict successor decreases delete distinct pairs in P(X)×Y. Thus the chain stabilizes before the Hartogs ordinal of this set, at K*. Once an equality of successive stages occurs, all further stages coincide. This construction does not assert that K_λ at a limit ordinal represents lifts in the inverse-limit Conv tower: coherent lifts would require separate justification.

Put U#=int K*(U) for U open. It is open, contained in f(U), and monotone. If y∈U# and V covers U∩f⁻¹(y) by opens, fixedness gives finite F⊆V with y∈int K*(∪F)=(∪F)#. Hence the triquotient finite-cover axiom holds. If K*(X)=Y the normalization X#=Y holds as well. Conversely for any open-valued assignment satisfying containment, monotonicity and the triquotient partial-fiber cover axiom, induction shows U#⊆K_α(U) for every open U. At a successor, the axiom supplies a finite union S of cover members with y∈S#⊆int K_α(S) (since S# is open); limits are intersections. Thus U#⊆int K*(U). A normalized assignment implies K*(X)=Y. In particular triquotience iff K*(X)=Y, and the displayed sharp assignment is maximal among such assignments, with or without normalization.

For m826, finite/omega capture from ALL-LEVELS.md says omega-surjectivity iff K_ω(X)=Y. The remaining classification requires determining when this implies K*(X)=Y for every map into the given Y. The fixed-point reduction alone is not that classification.

## More targets for m826

Suppose Y consists of isolated points and a single nonisolated point y, and only finitely many ultrafilters converge to y. For any biquotient surjection f, use the 2-surjectivity theorem to choose a convergent lift at x_i above y of each such ultrafilter v_i (principal included). Set U#=(f(U) minus {y}) union {y if every x_i belongs to U}. When y is included, f(U) belongs to all convergent ultrafilters at y, hence is a neighborhood of y by the ultrafilter extension principle; all other points are isolated, so U# is open. Containment, monotonicity and normalization follow. For a cover of the partial fiber of U above y∈U#, finitely many cover elements cover all chosen x_i; their union has y in its sharp image. For isolated y'∈U# one cover element suffices. Thus f is triquotient. This includes the one-free-ultrafilter examples in ALL-LEVELS.md and finite-ultrafilter neighborhood systems.

The property "every biquotient surjection onto Y is triquotient" is local on an open cover of Y: pullbacks to each open member remain biquotient; choose local sharp assignments, and define the global U# as the union of the local sharp images of U intersected with the corresponding inverse images. Each point in a sharp image belongs to one local assignment, whose partial-fiber axiom supplies the finite witness. Likewise the property with omega-surjectivity in place of biquotience is local, using the pullback stability of each finite level established in ALL-LEVELS.md. Therefore open covers by the special targets just constructed yield more sufficient cases for m826, not a general classification.

## m827: a marginal-determination sufficient condition

Let R_S be the convergence relation, G_S=Conv(S) its graph, a_S:G_S→U(S) and p_S:G_S→S its first and second projections. In the relation lifting U(R_S), a pair (B,v) is witnessed by an ultrafilter W on G_S having a_*W=B and p_*W=v. Suppose the pair of marginals determines W uniquely on G_Y. Then U-3-surjectivity implies 3-surjectivity: given W on G_Y and y with v=p_*W→y, let B=a_*W. Lift the U-chain B→v→y to B_X→u→x using U-3-surjectivity. By relation lifting, choose Z on G_X with first marginal B_X and second marginal u. Its image under Conv(f) has both marginals B,v, hence equals W by uniqueness. As u→x and f(x)=y, this is a lift of the original point of Conv²(Y). The lower levels lift by projection. Conversely 3-surjectivity implies U-3-surjectivity by choosing a witness W for the relation pair and lifting it. Apply the published effective descent theorem.

In particular the uniqueness hypothesis holds for Hausdorff Y, since a_Y is injective. It also holds if all points that are limits of any multiply-convergent ultrafilter lie in a fixed finite subset F⊆Y. If the second marginal contains F, it is principal at one y∈F and both graph ultrafilters are concentrated on that fiber, on which a is injective. Otherwise both concentrate on p⁻¹(Y\F), on which a is injective. This yields additional sufficient cases for m827, without settling the unrestricted implication.

## Regression

Independent finite-chain enumeration: 2041 surjective monotone maps between naturally labelled finite posets, all subsets of their domains, capture levels 1–4, 126576 comparisons, no discrepancies. This checks finite cases only and does not replace the written proofs.
