# Nested finite readers: metrizable domains and arbitrary products

Luis Noguera — 2026-12-14. Base main bb47fe499ca4b8cb58a67be6a338d8f38fccc079. Partial advance for m1224 (Chapter 55 Problem 9, draft PDF p.603). The universal question is still explicitly asked in Tkachuk, Cp-theory in 2022, Problem 3, https://www.jstage.jst.go.jp/article/qagt/41/2/41_75/_pdf/-char/en . No claim of priority or resolution for arbitrary Tychonoff spaces. Classical inputs: paracompactness of metrizable spaces and subordinate locally finite partitions of unity. The project contribution here is the nested-reader and single evaluation rank construction. All topology is written; the abstract finite-index kernel is a separate audit.

## 1. Nested discrete grids

Let (X,d) be a nonempty metric space, and choose a basepoint a. Put epsilon_n=2^(-n), n>=1. Choose a maximal epsilon_1-separated subset D_1 containing a; recursively extend D_n to a maximal epsilon_(n+1)-separated set D_(n+1). Existence follows by Zorn, since the previous set is still separated at the smaller threshold. Each D_n is closed discrete: a ball of radius epsilon_n/3 meets at most one element, and any point not in D_n has a neighborhood missing that element as well. Maximality implies every point is within distance epsilon_n of some center, unless already a center.

For d in D_n let U_(n,d)=B(d,2 epsilon_n) minus (D_n\{d}). These open sets cover X, and d belongs only to its own member. A paracompact Hausdorff space admits a locally finite partition of unity subordinate to an arbitrary indexed open cover. Thus choose continuous functions e_(n,d):X→[0,1] with sum 1, a locally finite family of supports subordinate to U_(n,d). To obtain the indexing if a partition subordinate to a refinement is used, sum the partition members assigned to the same U_(n,d); local finiteness makes these sums continuous and the grouped family locally finite. At each center c in D_n only e_(n,c) can be nonzero, so e_(n,d)(c)=delta_(d,c).

For a finite set T of distinct sample points, include a in T and choose n large enough that distances between distinct points of T exceed 4 epsilon_n. The finite sets of indices of e_(n,d) nonzero at distinct sample points are disjoint: a single ball of radius 2 epsilon_n cannot contain both. Each active index set is finite by local finiteness. Therefore any prescribed rational values on T are interpolated exactly by a finite rational linear combination of the e_(n,d), assigning the desired value to every active coefficient for each point. At a the only active coefficient is that of e_(n,a).

## 2. A single rational evaluation ranks the grids

Fix a bijection r:Q→N_positive, or any enumeration without repetition of Q indexed by positive integers. Write q_n=r^{-1}(n). Every nonempty real interval contains q_n for arbitrarily large n, because it contains infinitely many rationals.

Let L_n be the finite rational span of the e_(n,d), and set
    A_n={g in L_n:g(a)=q_n}, A=union_n A_n.
These slices are disjoint; each g∈A has uniquely determined level n=r(g(a)). Density: for any finite pointwise interval test, include a as an extra coordinate (if a was not tested impose no constraint there, or choose any nonempty open interval). Choose arbitrarily large n with q_n in the required interval at a. By Section 1, pick rational values inside the other test intervals and interpolate all samples with g∈L_n and g(a)=q_n. Empty tests pose no issue.

For g∈A_n the coefficients of its finite expansion are its evaluations at D_n; this expansion is unique because the reader values are Kronecker. Fix another injective rank s:Q→N with s(0)=0. Put
    W_g={h∈A: r(h(a))>=n, and
            s(h(d))>=s(g(d)) for all d∈D_n with g(d)≠0}.
These are open in A: all involved coordinates are rational throughout A? At a yes. At a point d∈D_n, h at level m<n can have nonrational values because e_(m,c)(d) may be nonrational. This causes no problem: express each comparison as excluding the finite set of rationals of lower s-rank. On h of level m>=n the value h(d) is rational, since D_n⊆D_m and h∈L_m. The level restriction itself excludes finitely many rational values at a. Thus W_g is a finite intersection of complements of finite closed evaluation sets and contains g.

Fix h∈A_m. If h∈W_g then n<=m. For each such n, h has finite nonzero restriction on D_n, since D_n⊆D_m. The support of g on D_n must lie in that finite support, and for each coordinate the permitted coefficient ranks are bounded by s(h(d)). Hence only finitely many g∈A_n can have h∈W_g, by injective finite coefficient recovery (m1234). There are only finitely many n<=m. Consequently the indexed family (W_g:g∈A) is point-finite. For any subspace S⊆A and any relatively open cover, intersect S∩W_g with a chosen cover member containing g, for each g∈S. This is a point-finite open refinement. A is hereditarily metacompact.

This completes the metrizable-domain result without separability, compactness or local compactness assumptions. X empty gives a singleton function space. The dense subset need not be a linear subspace, since its slices have different marker values.

## 3. Arbitrary products of metrizable spaces

The same construction extends to X=product_{i∈I} X_i for arbitrary nonempty metric factors, without any bound on I. Choose basepoints a_i and grids D_(i,n) as in Section 1 for each factor. Normalize the level n basis in each factor by taking the constant 1 and e_(i,n,d) for d≠a_i. Its finite rational span is not asserted to equal the previous unnormalized span (1 may be an infinite sum); it still interpolates every finite sample at sufficiently fine levels. Indeed assign the required value at a_i to the constant, subtract that value from the other desired values, and use the active nonbasepoint indices for the other samples. At sufficiently fine levels their supports are separated from a_i. Readers for the normalized system are delta_(a_i) for the constant and delta_d−delta_(a_i) for e_(i,n,d). All nonconstant vectors vanish at a_i.

For n fixed use finite tensors on the product: constant 1, and products of finitely many nonconstant basis functions from DISTINCT factors. Label each tensor by its finite set of pairs (i,d) (at most one per factor, d∈D_(i,n)\{a_i}). The empty label denotes 1. Its reader is the product of the selected difference evaluations, with all coordinates outside its finite support evaluated at a_i. Explicitly expand the product of differences as a finite alternating sum of evaluations at points whose chosen coordinates are either d or a_i. For the empty label the reader is evaluation at the global basepoint a. All readers are continuous linear forms for the pointwise topology. Biorthogonality follows factor by factor: a missing index factor is annihilated by the difference reader; an extra factor is evaluated at its basepoint and vanishes; equal supports give the product of Kronecker deltas. Thus the normalized rational finite span L_n has unique finite coefficients.

Crucial compatibility for n<=m: the level n reader table of every element of L_m is finitely supported. For a single level m basis tensor, only the level n tensor of identical factor support and identical centers can have nonzero reading, and that exists only when all its centers belong to the corresponding nested D_(i,n). The empty tensor reads the constant and nothing else. This uses the exact Kronecker relation on D_(i,m) and D_(i,n)⊆D_(i,m). It extends by linearity to every finite combination. The readings are rational at all these earlier scales.

Set A_n={g∈L_n:g(a)=q_n} as above. To prove density of their union, include the global basepoint in a finite distinct set of product sample points T. Choose finitely many factors separating every pair. At all sufficiently large n, in every one of these finitely many factors the normalized span interpolates any rational values on the finite distinct projected samples including a_i. For each sample point t≠a, construct its indicator on T as a product over the chosen factors of functions with values 1 at t_i and 0 at other projected sample values (include a_i among those values). The rational product belongs to L_n and vanishes at a because some factor distinguishes t from a. Let b_t be desired rational sample values, with b_a=q_n. Then g=q_n+sum_(t≠a)(b_t−q_n) times the indicator of t interpolates every sample. Choose large n with q_n inside the interval at a, as before. This also handles singleton samples, singleton factors and the empty product.

Use W_g defined by the level rank at a and the finitely many nonzero tensor coefficient readings of g, replacing evaluation at d by the corresponding level n reader. Define the rank tests as exclusion of the finitely many lower-ranked rational values; they are open on A even if a reading of a lower-level element is not rational. For h∈A_m the level restriction forces n<=m, so every reader value is rational and its support finite by compatibility. As in Section 2 only finitely many centers at each of finitely many levels can contain h. This gives a dense hereditarily metacompact subspace of Cp(product X_i).

The result concerns actual products, not arbitrary subspaces of products. Restricting the tensor functions to a subspace can destroy the readers or their independence. In particular every Tychonoff space embeds into a product of intervals, but that observation does not solve m1224.

## 4. Abstract invariant and audit scope

The common sufficient condition is a sequence of continuous finite-observation linear systems with:
(i) injective finite coefficient codes on each rational span L_n;
(ii) finite rational reader table of each element of L_m at every n<=m;
(iii) arbitrarily fine finite interpolation with a prescribed rational value at a fixed basepoint;
(iv) a marker rank whose initial segments are finite.

Only downward compatibility of the readers is required, not a single global biorthogonal system. The finite dominance argument is the audited kernel from m1234. Section 3 is a new written product transfer. We do not assert that every Tychonoff space admits such systems, nor claim historical priority. The separate Lean kernel checks the finite union of bounded level-fibers using arbitrary code maps; the topology, density and construction of grids are written. m1224 remains unregistered as a full solution.
