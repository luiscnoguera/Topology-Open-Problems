# One-object spectral recovery for generalized normal functors

**Visual proof**

- [m1429 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/9d5ea155b072af0a27c1235985f74441c44c8b65/media/proof-series/m1429-visual-proof.mp4)

Chapter 60 Q5.8 (m1429), draft PDF page 670. Main checked at 4f09b0a7f1a447498a170f0004e20462bc5a3ec5. Source: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=670 . Parsed question and normality axioms checked; screenshot retrieval failed. Q5.8 asks for a counterpart of Shchepin's spectral theorem for tau-normal functors. The ordinary spectral theorem assumes suitable completeness/continuity of the index spectra. Compare Shchepin, Inverse spectra, https://doi.org/10.1016/S0924-6509(96)80002-X ; also the standard sigma-complete same-index statement in https://arxiv.org/pdf/math/0507062 (Proposition 2.3). Credit the classical compact-space spectral argument, Hilbert cube embedding theorem, compact quotient theorem, and representation of compact Hausdorff spaces by metric coordinate images. The contribution is the single-object kernel recovery below. It removes the bicommutativity assumption in FINITE-DIAGRAM-SPECTRAL-RECOVERY.md. No priority claim.

## 1. One-object descent

Write Q=[0,1]^N. Let H,F,G be endofunctors of Comp preserving embeddings and directed inverse limits. Let p:H→F be an objectwise surjective natural transformation and a:H→G any natural transformation. Then the following conditions are equivalent:

(a) a factors naturally through p;
(b) a_Q is constant on fibers of p_Q.

Necessity is immediate. For sufficiency, first take a compact metric X and a closed embedding j:X→Q. If p_X(x)=p_X(y), naturality gives p_Q H(j)(x)=p_Q H(j)(y). By (b), G(j) a_X(x)=G(j) a_X(y). The map G(j) is injective, so a_X(x)=a_X(y). This includes X empty, for the empty-preserving functors under consideration.

For arbitrary compact Hausdorff X, embed X into a cube [0,1]^J (using continuous real functions separating points from closed sets). Write X as the inverse limit of its finite-coordinate images X_A, A finite subset J, with projections r_A:X→X_A. These images are compact metric. The limit identification is bijective: compatible coordinate values determine an element of the cube, and the finite intersection property forces it into X. It is a homeomorphism by compactness. If p_X(x)=p_X(y), naturality of p gives equal p_{X_A}-images of H(r_A)(x),H(r_A)(y). The metric case yields equal G(r_A)-images of a_X(x),a_X(y). Since G preserves this inverse limit, its projections jointly separate points. Thus a_X(x)=a_X(y).

Now each p_X is a compact Hausdorff quotient, and a_X is constant on its fibers. The unique factor b_X:F(X)→G(X) is continuous. For f:X→Y, naturality gives b_Y F(f) p_X = G(f)b_X p_X. Cancel p_X to prove b natural. Uniqueness likewise follows from surjectivity. This does not require F, G or H to be bicommutative. In fact the proof only uses the embedding and inverse-limit axioms on G.

The same argument gives uniqueness of natural transformations from equality on Q, using an identity p and comparing the two transformations directly. In contrast to the earlier finite-diagram existence theorem, one need not extend an arbitrary component map at Q: the descent is guaranteed by the existence of a on H and the kernel inclusion on Q.

## 2. Factorization into a small-weight functor

Let kappa be an infinite cardinal, A a directed set with an upper bound for every subset of size at most kappa. Let (F_i, p_ij) over A be an inverse system of generalized normal functors, with natural objectwise surjective bonding maps, and let H be the pointwise limit, with projections P_i. Assume w(G(Q))≤kappa for the target functor G. For a natural a:H→G, the continuous map a_Q factors through some P_i(Q).

Indeed choose ≤kappa open neighborhoods V of the diagonal of G(Q)^2 whose intersection is the diagonal. Such a family is given by unions of U×U over finite basic open covers, with the trivial one-element cases automatic. For each V the compact set of pairs in H(Q)^2 whose a_Q-images fall outside V is disjoint from the diagonal. The open sets where one projection P_j(Q) distinguishes a pair cover this compact set, hence a finite subcover suffices. Take a common upper bound i for all the chosen indices (at most kappa, or none if the target is a singleton). Then ker P_i(Q)⊆ker a_Q. The projections P_i are objectwise onto by compactness of the inverse system with surjective bonding maps. Section 1 gives a unique natural b:F_i→G with a=b P_i. No assumption about the number of objects or maps in Comp is involved.

The analogous factorization holds for an ordinal chain of length a regular uncountable cardinal lambda with all target weights strictly below lambda: use fewer than lambda indices, bounded by regularity.

## 3. Spectral counterpart on kappa-complete directed sets

Here are explicit hypotheses matching the usual common-index spectral theorem. Let kappa be infinite and A a nonempty directed partially ordered set in which every nonempty chain of cardinality ≤kappa has a supremum. (In particular A is ≤kappa-directed: recursively bound a well-ordering of any subset of size ≤kappa, taking suprema of intermediate chains at limit steps.) Let (F_i,p_ij) and (G_i,q_ij) be two systems of generalized normal functors indexed by A, with all objectwise bonding maps surjective. Require continuity at the supremum of each nonempty chain of size ≤kappa: evaluation at each compact space identifies the supremum stage with the inverse limit over the chain. Suppose w(F_i(Q)), w(G_i(Q))≤kappa. Let H and K denote the pointwise limits. Then every natural transformation a:H→K is induced by a morphism of the two systems restricted to a common cofinal kappa-closed subset B⊆A. Here kappa-closed means closed under suprema in A of nonempty chains of size ≤kappa. In particular, for naturally isomorphic H,K the cofinal subsystems are naturally isomorphic.

Proof. Write P_i:H→F_i and Q_i:K→G_i for the projections. Let B be the set of i for which Q_i a factors through P_i as a natural transformation b_i:F_i→G_i. By the preceding theorem, for each i there is j≥i for which Q_i a factors through P_j. Start at any i_0 and iterate this choice to get i_0≤i_1≤... . Let d=sup_n i_n. For every n, Q_{i_n} a factors through P_d by composing the chosen factor with p_{i_{n+1},d}. These factors are compatible because their composites with the surjection P_d are compatible. Continuity of the G system at d recovers b_d with b_d P_d=Q_d a. Thus B is cofinal.

For any nonempty chain C⊆B of size ≤kappa with supremum d, compose each b_i (i∈C) with p_{i,d}. They are compatible after cancellation of P_d. Continuity again gives b_d. Hence B is kappa-closed. Each b_i is unique, and for i≤j in B, q_ij b_j=b_i p_ij follows by cancellation of P_j. This gives the claimed morphism.

If a is an isomorphism, use simultaneously the factorization conditions for a and its inverse to define B'. The same alternating countable construction (at each step bound the two factor indices) proves cofinality; the same chain argument proves closure. At each i∈B' the two factors are inverse by surjective cancellation. Thus the induced morphism is a natural isomorphism of cofinal subsystems. All arguments are pointwise, hence compatible with naturality.

For different indexing sets satisfying the same completeness assumptions, pass to the product index set, pull back each spectrum along its respective projection, and apply the theorem there. The projections of the resulting cofinal system are cofinal; this gives isomorphic cofinal reindexings, not a claim of bijective order-isomorphic subsets of arbitrary different posets.

## 4. Regular uncountable chains

The same proof for continuous surjective chains indexed by a regular uncountable lambda, with stage weights <lambda, gives a closed unbounded set of indices on which a natural isomorphism of limits is induced by natural isomorphisms of stages. In the closure proof use any nonempty chain with supremum below lambda; in the cofinality proof countable suprema stay below lambda. Equivalently, one can use the club argument in the earlier finite-diagram note with Section 1 here replacing its bicommutative extension lemma.

## 5. Scope and checks

This gives an affirmative counterpart to the existential formulation of m1429 in the full category of generalized normal functors (not just its bicommutative subcategory), under standard completeness, weight, continuity and surjectivity hypotheses of spectral theorems. The question does not specify an unconditional theorem for arbitrary systems, and such a claim is not made. Surjectivity is essential to this proof: it lets a component factor descend to the entire stage and yields uniqueness. Neither singular-cardinal regular-chain factorization nor arbitrary noncontinuous spectra are asserted. The ordinary compact-space spectral theorem is a credited antecedent; the one-object descent is the written project transfer. The finite auxiliary Lean kernel will check the kernel-inclusion transfer along an embedding, joint-separation recovery, quotient factorization and compatibility by cancellation; no claim of full categorical formalization. The affirmative counterpart is registered following the scoped audit.


## Verification

[Audit 49455942066](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49455942066) passed at 74b13ffde0c9684a43d27a2538d68294ec9a0f5f with warnings as errors. Seven declarations compiled, five with no axioms, the other two using only Classical.choice and/or Quot.sound. No sorryAx. The spectral theorem's compactness, index and categorical arguments remain a complete written proof, not an end-to-end Lean formalization. The new core proves the kernel descent and factor uniqueness; its labelled-tuple lemmas also support the separate partial constructions for m1425 and m1426.
