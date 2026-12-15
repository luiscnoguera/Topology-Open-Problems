# Countable-power transport through vanishing block oscillation

Luis Noguera research program — 2026-12-14. Base main 1aa50184acef781ae9691077b8abce74fb39f183, research base 2a9fdf5a6c043949442d8fc0fc77d4650ff1dc90. Partial advance on m1231/m1221, not a general marginal closure. This continues COUNTABLE-MODULUS-RECOVERY.md, removing its global countable fiber separation condition in a different class. Classical antecedents: Pol–Okunev on zero-dimensional compact domains (Okunev, CMUC 50 (2009), 629–635, Theorem 2.2, https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0904/okunevol.pdf); generalized Alexandroff duplicate function-space decompositions (https://doi.org/10.2478/s11533-006-0018-5); recent ordinary Alexandroff duplicate results, Topology Appl. 370 (2025), 109434, https://doi.org/10.1016/j.topol.2025.109434. The construction below is an explicit written extension; no novelty or end-to-end Lean claim.

## 1. Compact block coding of a c0 sum

Let (K_i)_{i in I} be arbitrary nonempty compact metrizable spaces. Let H be the space of families h=(h_i) with h_i∈C(K_i,R) and, for every eps>0, {i: ||h_i||∞≥eps} finite. Give H the topology of all point evaluations (i,x), x∈K_i. Every family in H is uniformly bounded over all i, since the level ≥1 is finite. H is complete under its supremum norm: uniform limits are continuous on each block and preserve vanishing outside finite sets by using a smaller threshold. The empty I case is the zero space.

For every i choose a sequence (v_{i,k})_{k∈N} enumerating a countable norm-dense rational vector subspace of C(K_i), with v_{i,0}=0 and no other term zero. Such a subspace exists by norm separability of C(K_i); its closure under subtraction will be used below. Put N*=N∪{∞}, the one-point compactification of the discrete natural numbers, and let Q=(N*)^(I×N), compact Hausdorff. The parameter space is B=N^N with its product of discrete topologies.

Define P⊆B×Q as the set of (s,a) satisfying:
* a(i,n)∈{0,...,s(n)} for every i,n;
* for each n there are at most s(n) indices i with a(i,n)≠0;
* for n≥1 and all i, ||v_{i,a(i,n)}||∞≤2^(-n).
No bound is imposed on norms at level n=0.

P is closed. A failure of the first condition is open, since fixing s(n) excludes a finite clopen set of N*. A failure of the second within the first condition is witnessed by s(n)+1 distinct coordinates with nonzero labels, an open finite-coordinate test. A failure of the third within the first condition is witnessed by one finite label at a fixed i,n, which is isolated in N*. Thus every point outside P has an open neighborhood disjoint from P, including points with infinite labels. For fixed s the fiber is compact.

Define T:P→H by
    T(s,a)_i = sum_{n≥0} v_{i,a(i,n)}.
For n≥1, the uniform bound 2^(-n) gives uniform convergence on the entire disjoint sum of the K_i. Each level has finite block support and continuous functions on each block, hence belongs to H. Completeness gives T(s,a)∈H. For continuity in the pointwise topology, fix any (i,x) and eps>0. Choose N so that twice the common norm bound on the tail beyond N is <eps. The first N+1 labels at i are finite and isolated, so fixing them makes the difference of the recovered values at (i,x) smaller than eps. This proves continuity of T.

T is onto: for h∈H and n≥0 choose a finitely supported family b_n with each b_{n,i} in the chosen rational vector subspace, and ||b_n-h||∞<2^(-n-2). This is possible by discarding all blocks of norm <2^(-n-3) and approximating each of the finitely many remaining blocks within that tolerance. Set c_0=b_0 and c_n=b_n-b_(n-1) for n≥1. Then c_n has finite block support, and
    ||c_n||∞ < 2^(-n-2)+2^(-n-1) < 2^(-n).
Each coordinate is one of the enumerated values by closure under subtraction. Encode all c_n by finite labels and choose s(n) large enough to bound both their support counts and the largest of their finitely many nonzero labels (zero suffices for an empty support). This defines a point of P. The partial sums are b_n and converge uniformly to h. Thus T is a continuous surjection.

In particular H is a continuous image of a closed subspace of B×Q. This explicit representation is enough for all the following product arguments; no extra covering property of H is assumed.

## 2. A compact space obtained by attaching clopen metric blocks

Let Z be a nonempty compact Hausdorff space, let p:I→Z be any map of sets, and use the compact metrizable blocks K_i of Section 1. Form X as the disjoint union of Z and all K_i. Each K_i is an open subspace with its original topology. A basic neighborhood of z∈Z is
    U ∪ union {K_i : p(i)∈U, i∉F},
where U is open in Z containing z and F is a finite subset of I. These sets, together with the opens of each block, define a topology by the finite intersection rule. Each K_i is also closed, because it can be omitted from every neighborhood of a base point; Z is closed.

X is Hausdorff: distinct base points can be separated by disjoint U, distinct blocks by their own opens, and a block can be excluded from a neighborhood of any base point. Compactness: from an open cover of X select finitely many basic neighborhoods of base points contained in members of the cover, whose U cover Z. All blocks except at most the union of their finite exceptional sets are covered in their entirety. Cover the finitely many remaining compact blocks by finitely many original members. The map r:X→Z equal to the identity on Z and p(i) on K_i is continuous (preimages of open U are the above basic unions with no exceptions), and is a retraction.

For f∈Cp(X), set g=f|Z and h_i=f|K_i−g(p(i)). The continuous difference f−g∘r vanishes on Z. For eps>0 its closed level set |f−g∘r|≥eps is compact and contained in the union of the open blocks; therefore it meets only finitely many blocks. This gives h∈H, since maxima on compact K_i are attained. Conversely, any h∈H gives a continuous function on X by setting it equal to zero on Z and h_i on K_i: at a base point, exclude the finitely many blocks with norm≥eps. Adding g∘r recovers f. All these operations are continuous in the pointwise topology coordinate by coordinate, so we have a linear homeomorphism
    Cp(X) ≅ Cp(Z) × H.

## 3. Exact preservation of countable-power Lindelöfness

If E=Cp(Z) has Lindelöf countable power, E^N×B is Lindelöf: B=N^N embeds as a closed subspace of E^N via constant integer functions in each factor, and E^N×E^N is homeomorphic to E^N by reindexing. Consequently E^N×B×Q is Lindelöf (Q compact). The product with the closed code space P is closed there, so E^N×H is Lindelöf as a continuous image.

For countably many H factors, P^N is closed in B^N×Q^N; reindex B^N≅B and Q^N remains compact. Hence the same proof gives E^N×H^N Lindelöf. By Section 2 this is Cp(X)^N. The converse follows from the continuous surjection Cp(X)→Cp(Z) by restriction, using the retraction to extend functions. We have proved the exact equivalence
    Cp(X)^N Lindelöf iff Cp(Z)^N Lindelöf.

If Z is zero-dimensional, Cp(X) Lindelöf implies Cp(Z) Lindelöf by that same surjection. Pol–Okunev gives Cp(Z)^N Lindelöf, and the equivalence above gives Cp(X)^N Lindelöf. Therefore Cp(X)^2 is Lindelöf and metacompact. This answers m1231/m1221 for all such attached-block compacta, with no bound on the number of blocks.

## 4. Strict escape from the previous countable-fiber condition

Suppose uncountably many K_i are copies of [0,1]. Any continuous real f on X is constant on all but countably many of these blocks: the h_i in Section 2 are nonzero only on the countable union of their finite positive-threshold supports. For any countable family of continuous real functions, some entire interval block is constant for every member of the family. Also any continuous map from X to any zero-dimensional Hausdorff space is constant on each connected interval block. Thus there can be no embedding of X into a product Z'×M with Z' compact zero-dimensional and M compact metrizable: a countable separating family for M composed with its projection could not distinguish two points of one such block, while the Z' coordinate is constant on that block. This verifies that the present theorem genuinely reaches beyond the class in COUNTABLE-MODULUS-RECOVERY.md.

For a concrete nonvacuous example take Z a singleton and uncountably many interval blocks. Cp(Z)=R has Lindelöf countable power. The new argument proves Cp(X)^N Lindelöf although no previous global countable fiber separation exists. The statement covers arbitrary compact zero-dimensional bases with Lindelöf Cp, not just that example.

## 5. Limits and status

The general m1231/m1221 are not closed. The substantive hypothesis is now the existence of a compact base retraction and vanishing block oscillation with independently recoverable metric blocks; arbitrary compact domains need not have this decomposition. Neither does the proof give metacompactness under the weaker merely-metacompact antecedent in m1230/m1220, since continuous images need not preserve metacompactness. This is a complete written proof of the restricted theorem, not a Lean audit or a historical priority claim. No ledger edits.