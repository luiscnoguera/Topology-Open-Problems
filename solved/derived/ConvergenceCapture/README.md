# Recursive finite capture for convergence lifting

Luis Noguera — 14 December 2026. Written proofs with a fully checked generic successor kernel. No historical priority claim. The book's original questions are Chapter 39, Problems 2, 3 and 5 (draft m822, m823, m825, PDF pp. 379, 380, 383; printed 1002, 1003, 1005). See [the authors' chapter](https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf).

## The operator and its theorem

For a continuous map f:X→Y define K₀(A)=f[A] for every subset A⊆X. Recursively, y∈K_{j+1}(A) means:

For every family V of open subsets of X covering A∩f⁻¹(y), there exists a finite F⊆V such that y∈int_Y K_j(∪F).

Empty families and empty finite unions are allowed. All sets and interiors refer to the original spaces. Each K_j is monotone in A. The characterization below is valid for arbitrary topological spaces, without separation, compactness or countability assumptions.

Write C_j(S)=Conv^j(S), f_j=Conv^j(f), and p_j:C_{j+1}(S)→C_j(S) for the second projection. Put q_0=id and q_{j+1}=q_j∘p_j. In the ultrarelational convergence structure on C_j(S), j≥1, an ultrafilter W on C_j(S) converges to (v,t) exactly when (p_{j-1})_*W=v.

**Compressed successor representation** (Clementino–Hofmann, 2002, §4). For j≥1 a point of C_j(S) is equivalently its leading ultrafilter W on C_{j-1}(S) and its original root s, with (q_{j-1})_*W converging to s in S. For j=1 this is immediate. For j+1 the leading ultrafilter of the predecessor is forced to be (p_{j-1})_*W. Induction reconstructs the unique predecessor from it and the root. This description is natural in S because projections and pushforwards commute.

**Recovery.** For every j, A and y, y∈K_j(A) iff every t∈C_j(Y) rooted at y lifts along f_j to a point rooted in A.

Proof: the base j=0 is exactly y∈f[A]. At the successor, abbreviate P=C_j(X), Q=C_j(Y), g=f_j, r=q_j on X, s=q_j on Y. A compressed target is (W,y) with W an ultrafilter on Q and s_*W→y. At a prescribed x∈A∩f⁻¹(y), a lift exists iff every open neighborhood N of x satisfies H(N):=g[r⁻¹(N)]∈W. Necessity follows by pushing forward a lifting ultrafilter. For sufficiency, the inverse images under g of W-large sets together with r⁻¹(N) have the finite intersection property: intersect finitely many target sets and source neighborhoods, and use H(N)∈W. Extend to an ultrafilter Z; g_*Z=W since both are ultrafilters, and r_*Z→x.

If a target W has no lift rooted in A, choose a bad open neighborhood N_x with H(N_x)∉W for each x in the partial fiber. These form a cover. For any finite union O of its members, H(O) is a finite union of W-small sets. No neighborhood V of y can satisfy s⁻¹(V)⊆H(O), since s⁻¹(V)∈W. By induction that inclusion is exactly V⊆K_j(O). Thus capture fails.

Conversely if capture fails for a cover, the sets s⁻¹(V) for neighborhoods V of y together with the complements of H(N) for cover members N have the finite intersection property: failure of capture says no finite union H(O) contains s⁻¹(V). Extend to W. At every x of the partial fiber some cover member containing x has W-small image, so no lift exists. This proves the successor equivalence, even for an empty partial fiber.

Each p_j is surjective: p_0 by principal convergence, then lift the predecessor's leading ultrafilter along the preceding surjective projection. Thus f_j surjective implies all earlier f_i surjective (by naturality and these projections); also K_{j+1}(A)⊆K_j(A) by lifting through a higher-stage projection and descending. With the authors' numbering n-surjective means f_i surjective for every i<n. Consequently:

- f is n-surjective iff K_{n-1}(X)=Y, for every integer n≥1.
- f is omega-surjective iff K_j(X)=Y for every finite j.

## m822 — effective descent by original open sets

By the Reiterman–Tholen effective descent theorem in its Conv form (Clementino–Hofmann, theorem on p.5 of the chapter), effective descent is 3-surjectivity. Hence exactly K₂(X)=Y. Equivalently, every open cover of each entire fiber has a finite union O with y∈int K₁(O); membership z∈K₁(O) means every open cover of O∩f⁻¹(z) has a finite union whose image contains a neighborhood of z. This is an intrinsic two-layer open-cover criterion, not an assertion that f is open.

## m823 — an open-lattice assignment

Define the canonical U#=int K₁(U) for U open. Effective descent is equivalent to existence of a map # from open subsets of X to open subsets of Y satisfying:

1. U#⊆K₁(U) (hence U#⊆f[U]);
2. X#=Y;
3. U⊆V implies U#⊆V#;
4. For every y and nonempty directed family of opens covering f⁻¹(y), some S in the family has y∈S#.

If K₂(X)=Y, the canonical assignment has these properties: capture supplies a finite union and directedness contains it in one member. Conversely apply (4) to the directed family of finite unions of an arbitrary open cover (including the empty union). By (1) and openness, y lies in int K₁(S), yielding K₂(X)=Y. The assignment is maximal among open-valued assignments satisfying (1). Condition (1) is genuinely the strengthened containment test; ordinary containment in f[U] alone is not asserted sufficient.

## m825 — structural properties and the sequential limitation

The displayed finite and omega criteria answer the intrinsic characterization request. Every finite level and omega are closed under composition. They are stable under arbitrary topological pullback: inductively C_j(X×_Y Z)→C_j(X)×_{C_j(Y)}C_j(Z) is surjective. At stage zero it is bijective. At the successor, compatible leading ultrafilters u and v have equal pushforwards to C_{j-1}(Y). On the set-theoretic fiber product, inverse images of their large sets have FIP because their images lie in the common ultrafilter. Extend to a coupling ultrafilter and lift it through the preceding surjective comparison. Its two root projections converge to the chosen roots, so its root converges in the topological pullback. The compressed representation gives the required common lift. If f_j is surjective, use this comparison to lift any point over Z. Finite products follow from pullback and composition.

Strict hierarchy: for each n≥1 let Y be the specialization chain of n+1 points and X the disjoint union of copies of its n-element subchains, with f the union of inclusions. In finite spaces all ultrafilters are principal; by the Conv definition C_j consists of convergence chains of j+1 terms, with repetitions allowed. Every chain of at most n terms fits inside one component, but the chain of all n+1 distinct points cannot lift. Thus f is n-surjective and not (n+1)-surjective. Credit: finite chain-lifting criteria in Janelidze–Sobral and Clementino–Hofmann.

Sequential closure alone cannot characterize these classes in full generality, even on countable Hausdorff spaces. Let Y=N∪{∞}, with isolated natural numbers and neighborhood traces at ∞ from a free ultrafilter v on N. Every convergent sequence is eventually constant: a sequence with infinitely many terms in N either has a repeated term on an infinite subsequence (exclude that point), or an injective subsequence whose range can be split into two infinite disjoint sets, at least one outside v. Exclude that set to contradict convergence. Thus Y has the same sequential closure as its discrete version. The identity from discrete Y to Y is a continuous bijection, not a quotient map, hence not 2-surjective. The discrete identity is omega-surjective. Their functions and sequential closures coincide. No general assertion equating omega and Omega is made here.

## Verification and credit

[CaptureCore.lean](CaptureCore.lean) proves the abstract finite-cover elimination, prescribed-ultrafilter lift criterion and generic successor equivalence using actual Mathlib topological spaces and ultrafilters. [Successful audit 49406149836](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836), at [6249970c](https://github.com/luiscnoguera/Topology-Open-Problems/commit/6249970c5d21fb62f05ca3e0cf98f4393549bef4), Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b, warnings as errors. The three checked declarations finite_capture_ultrafilter, lift_iff_images, capture_step use only propext, Classical.choice, Quot.sound. No sorryAx. The identifications with Conv iterations and published descent theorem, the sharp assignment, pullback argument and other corollaries are written mathematics, not an end-to-end Lean formalization. An earlier audit rejected two unused section variables, corrected before the successful run. Separate independent finite regression: 2,041 surjective monotone maps of naturally labelled posets, all subsets of their domains and four levels, 126,576 comparisons, no mismatches. Finite testing is not a proof.

Credit: J. Reiterman and W. Tholen, Effective descent maps of topological spaces, Topology Appl. 57 (1994), 53–69; M. M. Clementino and D. Hofmann, [Triquotient maps via ultrafilter convergence](https://sweet.ua.pt/dirk/artigos/2002/triquotient.pdf), especially §4, Theorem 5.2, Lemma 6.1 and Theorem 6.4; their [book chapter](https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf); E. Michael's open-lattice approach. The project contribution is the finite open-cover elimination on the original topologies and its recursive/assignment consequences, not the previously published tower compression or descent theorem. The literature priority audit is not exhaustive.

For additional written research on transfinite pruning, m826 and m827, see [TRANSFINITE.md](https://github.com/luiscnoguera/Topology-Open-Problems/blob/defd3793a8e8f77a098740b82b6cd5e3be9207ad/research/TwoLayerDescentCapture/TRANSFINITE.md). These further questions are not counted as resolved.
