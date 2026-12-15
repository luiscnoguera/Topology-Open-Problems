# Finite-diagram recovery and a spectral theorem for bicommutative functors

Chapter 60 Q5.8 (m1429), with links to Q5.1, Q5.2 and Q5.7. Source: draft PDF page 670, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf . Q5.8 asks for a counterpart of Shchepin's spectral theorem for tau-normal functors. The following is a written positive counterpart under explicit bicommutativity, regular-cardinal and continuous surjective chain assumptions. It is not claimed to settle the unrestricted or unspecified version. Classical inputs: compact Hausdorff quotient maps, finite clopen partition representation of zero-dimensional compacta, and standard compactness/cardinal arguments. No priority claim.

## 1. Finite restriction determines a natural transformation

Let F,G be functors Comp→Comp preserving inverse limits and surjections. A natural transformation eta:F→G is uniquely determined by its components on finite discrete spaces.

For a zero-dimensional compact K, the canonical inverse system of finite clopen partitions has limit K. The equation G(p) eta_K = eta_n F(p) for each finite partition map p:K→n determines eta_K, because the projections G(p) jointly separate points of G(K). For any compact X, take a zero-dimensional compact cover q:K→X, e.g. the Stone–Cech compactification of the underlying discrete set with the canonical surjection. Then eta_X F(q)=G(q) eta_K determines eta_X because F(q) is onto. Empty spaces present no difficulty for functors preserving the empty space. This uniqueness does not require bicommutativity.

## 2. Recovering existence from finite diagrams

Suppose additionally F is bicommutative. Let eta_n:F(n)→G(n) be continuous maps natural for all maps of finite discrete spaces, including empty sets. Assume F and G preserve closed embeddings and the empty space, as normal or tau-normal functors do.

For zero-dimensional K, use the clopen partition inverse system as above: naturality of the finite components produces a compatible family of maps from F(K) to G(n), hence a unique continuous eta_K:F(K)→G(K). For a continuous map between zero-dimensional compacta, each target finite clopen partition pulls back to a finite clopen partition of the source; composing the corresponding finite maps verifies naturality by joint separation.

For general compact X and a zero-dimensional cover q:K→X, put R={(u,v)∈K²:q(u)=q(v)}. R is closed and zero-dimensional. The kernel-pair square R→K, R→K over X is bicommutative. For a,b∈F(K) satisfying F(q)(a)=F(q)(b), bicommutativity of F supplies c∈F(R) with F(pr1)(c)=a and F(pr2)(c)=b. By zero-dimensional naturality,
    G(q) eta_K(a) = G(q pr1) eta_R(c)
                   = G(q pr2) eta_R(c) = G(q) eta_K(b).
Consequently G(q) eta_K is constant on fibers of F(q). Since F(q) is a compact Hausdorff quotient map, it factors uniquely through a continuous map eta_X:F(X)→G(X).

For naturality and independence of the cover, take any f:X→Y, covers q:K→X and r:L→Y, and the zero-dimensional compact M={(k,l)∈K×L: f q(k)=r(l)}. Its projection p:M→K is onto, and write t:M→L for the other projection. The zero-dimensional naturality equations for p,t and the defining quotient equations give
    eta_Y F(f) F(q) F(p)
      = eta_Y F(r) F(t)
      = G(r) eta_L F(t)
      = G(r t) eta_M
      = G(f q p) eta_M
      = G(f) eta_X F(q) F(p).
Cancel the surjection F(q)F(p). Applying this to the identity with different covers establishes independence. Empty cases are immediate. Thus restriction to finite discrete spaces gives a bijection of natural-transformation sets whenever the SOURCE functor is bicommutative. This is a recovery of existence as well as uniqueness, without requiring the target functor to be bicommutative.

## 3. Cardinal factorization from finite spaces

Let kappa be a regular uncountable cardinal. Suppose (F_i, p_ij) for i≤j<kappa is an inverse chain of normal or generalized normal functors (all axioms except exact weight), with objectwise surjective bonding transformations and every F_i bicommutative. Assume the pointwise inverse limit F exists as a functor satisfying the same preservation of inverse limits, surjections, embeddings and the empty space. In fact these properties pass to the pointwise limit in this situation: inverse limits commute, embeddings are detected coordinatewise, and lifts of a point along a surjection form a nonempty inverse limit of compact sets by the finite intersection property. Empty and singleton preservation are immediate. Bicommutativity passes by the identical compactness argument on the nonempty compact sets of common lifts at each stage. The pointwise limit projections P_i:F→F_i are surjective at each object.

Let G be another generalized normal functor with w(G(n))<kappa for every finite discrete n, and let alpha:F→G be a natural transformation. We prove alpha factors through a single P_i.

For each finite n, the continuous map alpha_n:F(n)→G(n) factors through one stage i_n. Here is the compactness proof. If G(n) is empty, F(n) is empty and the statement follows since P_i is onto; otherwise take a base of its topology of cardinal less than kappa. There is a family of open neighborhoods of its diagonal of size less than kappa whose intersection is exactly the diagonal: use unions of U×U over finite basic open covers. Any two distinct points can be excluded by a finite cover with no member containing both, using Hausdorffness and compactness. For each such diagonal neighborhood V, the compact set of pairs (x,y) in F(n)^2 with (alpha_n(x),alpha_n(y)) outside V is disjoint from the diagonal. Distinct x,y are distinguished by some projection P_j(n). The open sets of pairs distinguished at individual stages cover this compact set, so finitely many suffice. An upper bound of their indices therefore distinguishes all these pairs. Regularity of kappa bounds all the indices used for the fewer than kappa diagonal neighborhoods. Equality of the chosen projection now implies equality under alpha_n. The projection is a compact quotient map, giving the desired continuous factor.

There are only countably many finite objects in a skeleton of FinSet. Regular uncountability bounds all i_n by one i<kappa. Composing with bonding maps gives continuous components beta_n:F_i(n)→G(n) with alpha_n=beta_n P_i(n). They are natural for all finite maps: use naturality of alpha and P_i, and cancel the surjective P_i(n). Extend from the skeleton by isomorphisms. Section 2 recovers beta:F_i→G since F_i is bicommutative. Section 1 shows alpha=beta P_i, as both transformations agree on finite objects.

Thus factorization into a small-weight functor requires only the countable finite-object tests, even though the domain category has compacta of arbitrarily large weights.

## 4. Spectral counterpart for regular continuous surjective chains

Let two chains (F_i) and (G_i), i<kappa, satisfy the hypotheses of Section 3, with w(F_i(n)),w(G_i(n))<kappa for finite n. Require continuity at each nonzero limit index delta<kappa: the canonical maps F_delta→lim_{i<delta} F_i and G_delta→lim_{i<delta}G_i are natural isomorphisms (pointwise compact limits). Suppose the pointwise limits of the full chains are naturally isomorphic; identify them with H, and write P_i:H→F_i, Q_i:H→G_i.

By Section 3, for every i choose indices phi(i),psi(i)<kappa and transformations
    a_i:G_phi(i)→F_i with a_i Q_phi(i)=P_i,
    b_i:F_psi(i)→G_i with b_i P_psi(i)=Q_i.
Enlarge the indices if necessary so both are at least i.

Let C be the set of nonzero limit ordinals delta<kappa such that phi(i),psi(i)<delta whenever i<delta. This is closed and unbounded. Closure follows because each i below a limit of elements of C lies below one of those elements. For unboundedness start above any prescribed index and recursively choose a strictly increasing countable sequence whose next term is larger than all phi(i),psi(i) for i below the preceding term. Regularity gives such bounds, and the supremum of the sequence lies below kappa and belongs to C.

For delta∈C, the maps b_i composed with the F-bonding projection from F_delta to F_psi(i), for i<delta, are compatible: after precomposition with P_delta they equal Q_i, so compatibility follows by cancellation of P_delta. By continuity of the G-chain they determine B_delta:F_delta→G_delta with B_delta P_delta=Q_delta. The same argument yields A_delta:G_delta→F_delta with A_delta Q_delta=P_delta. The two composites are identities by cancelling P_delta or Q_delta. For delta<epsilon in C these isomorphisms commute with the bonding transformations, again by cancellation of the surjection P_epsilon. Thus the two chains have naturally isomorphic cofinal subsystems on C.

This is precisely the cofinal-isomorphism phenomenon in the classical spectral theorem, for the specified subcategory and chains. It includes the power functors classified in m1428 whenever the assumptions on their bonding transformations hold. The proof does not claim the result for singular kappa, arbitrary directed sets, non-surjective systems, or non-bicommutative functors. For arbitrary tau-normal functors the first missing step in this approach is existence of the extension of a finite natural transformation across a compact quotient: one cannot assume the common-lift property of Section 2.

## 5. Degenerate tests

Surjectivity is used to cancel stage projections, not merely to simplify notation. Without it, components on a limit image cannot determine maps on the rest of a stage. Bicommutativity is used only on kernel pairs. Without it, equal images in F(X) need not have a common witness in F(R); uniqueness still holds, but this proof gives no existence conclusion. Regularity is used when choosing a bound for all finite-object tests and forming the club C. No extra marginal count for m1429, which remains a restricted answer.
