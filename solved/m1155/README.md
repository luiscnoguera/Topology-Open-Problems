# m1155 · A topological test by finite lists

**Visual proof**

- [m1155: Finite lists test the Grothendieck property](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/2b664eb68e37e522c296e05aee1608ddf2f33683/media/proof-series/m1155-visual-proof.mp4)


Luis Noguera · [Chapter 52 Q7, p. 571](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=581). Characterize compact Hausdorff K for which C(K) has the Grothendieck property, meaning that every weak-star convergent sequence in the dual converges weakly.

## Forbidden configuration in K

For a nonempty finite list a of points of K, repetitions allowed, write a[E] for the fraction of entries in E. A test is a triple (V,F,k) with V open, F closed, closure(V) contained in F, and k a positive integer.

**C(K) is Grothendieck exactly when the following configuration does not exist.**

* Choose pairwise disjoint open U_n, closed H_n contained in U_n and a fixed rational δ > 0.
* Assign each test t an integer N(t).
* For every n and every finite collection of tests with N(t) ≤ n, there are two finite lists a,b of the same positive length satisfying
  - a[H_n] ≥ b[U_n] + δ,
  - a[V] ≤ b[F] + 1/k and b[V] ≤ a[F] + 1/k for each of the collected tests.

The criterion uses only opens, closed sets, integers and finite incidence counts. The lists may vary with the finite collection. Requiring a single sequence of atomic samples would not be justified for nonmetrizable K. This quantifier change is the point of the compactness argument below.

## From the configuration to failure

At fixed n regard the lists as empirical probabilities. The space of pairs of Radon probabilities is compact in the weak-star topology by Riesz representation and Banach–Alaoglu. Each inequality defines a closed set of pairs, since evaluation on an open set is lower semicontinuous and evaluation on a closed set is upper semicontinuous (by regularity and Urysohn functions). Compactness therefore supplies probabilities P_n,Q_n meeting the gap and **all** tests due by n.

Their differences are weak-star null. Indeed for continuous 0 ≤ f ≤ 1 and positive m use the m tests with V_i = {f > (i+1)/m} and F_i = {f ≥ i/m}, 0 ≤ i < m, at a common k. They are all due eventually. Pointwise, m f is at most one plus the sum of the V_i indicators and at least the sum of the F_i indicators minus one. Integrating gives

    |P_n(f) − Q_n(f)| ≤ 2/m + 1/k.

Let m and k grow and rescale arbitrary continuous functions. Yet (P_n − Q_n)(H_n) ≥ δ. By the Dieudonné–Grothendieck criterion a relatively weakly compact bounded family of measures has uniformly vanishing variation on pairwise disjoint open sets. Here |P_n − Q_n|(U_n) ≥ δ, so the sequence cannot converge weakly.

## From failure to the configuration

Subtract the limit from a weak-star convergent counterexample. Make each signed measure have total mass zero by subtracting its mass times one fixed point mass. The correction tends to zero in norm. The resulting weak-star null sequence is bounded by uniform boundedness and is not relatively weakly compact: on a weakly compact closure the continuous identity into the Hausdorff weak-star topology is a homeomorphism.

The converse Dieudonné–Grothendieck criterion gives disjoint open U_n with variation bounded below for corresponding members after extraction. One may choose increasing indices by thinning since any fixed finite set of measures has vanishing variation on this disjoint sequence. Reverse individual signs if needed so the positive parts have mass at least η > 0 there. The positive and negative parts have equal total mass, between η and a common upper bound M. Normalize each by this common row mass to obtain mutually singular probabilities P_n,Q_n with weak-star null difference and P_n(U_n) ≥ η/M. By mutual singularity and inner regularity choose compact H_n inside U_n of P_n-mass greater than η/(2M) and Q_n-mass zero. Shrink U_n around H_n to make Q_n(U_n) less than η/(8M). Fix a positive rational δ < η/(8M).

For each test a continuous separator equal to one on closure(V) and zero off F gives both test bounds with 1/(2k) eventually. Record a threshold N(t). For any finite collection due at n, partition K by membership in all the sets involved, including H_n and U_n. Approximate the two distributions on the nonempty atoms by rational probability vectors with a common denominator, using sufficiently small total error for the finitely many positive slacks. Repeat representatives according to the numerators. This gives precisely the finite lists required.

**Inputs.** Riesz representation, compactness of the dual ball, regularity and the classical [Grothendieck weak compactness criterion, Theorem 2.24 and references](https://repository.tudelft.nl/file/File_0f1b0538-5ded-4ba6-8e76-3a5b8eaaa3bf). The finite-list characterization is the project argument. [Lean scope](../../research/Compact-trace-audit.md) covers only the finite sum estimate. No priority claim.
