# Categorical quotient recovery and character thresholds

Research program: Luis Noguera. Two separate families from Chapters 40 and 41 of Open Problems in Topology II, verified against draft PDF pp. 396, 407–408 (one-based). Base main: c1183a8ac95e7199d6e2884cf564ee28953a6e78. All six marginal numbers were pending at that base; five have subsequently been registered as external-only and m913 as the explicit project transfer. No priority claim: the decisive existence and duality theorems are published results. The deductions below are explicit reconstructions, not new proofs of those deep theorems.

## Family A — m912, m913 and m916

Source: Chapter 41, Problem 31(i),(ii) and Question 34, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=407 .

A Hausdorff topological group G is c-compact if the projection of every closed subgroup of G × H into any Hausdorff topological group H is closed.

External existence input: A. A. Klyachko, A. Yu. Olshanskii and D. V. Osin, *On topologizable and non-topologizable groups*, Topology and its Applications 160 (2013), 2104–2120, Theorem 1.2, https://arxiv.org/abs/1210.7895 (v3, PDF page 2). The theorem gives hereditarily non-topologizable groups of the following four types: infinite finitely generated bounded exponent; finitely generated unbounded exponent; countable not finitely generated; uncountable. Hereditarily non-topologizable means every quotient of every subgroup admits only the discrete Hausdorff group topology.

### Quotient decoder

Let G be any such group, with the discrete topology. Fix arbitrary Hausdorff H and a closed subgroup S of G × H. Set P = pi_G(S), L = pi_H(S), N = {h : (1,h) in S}. The last set is closed in H by continuity of h ↦ (1,h). Conjugating (1,n) by (g,l) in S shows N is normal in L. Since N is closed, each map l ↦ l n l^-1 carries closure(L) into N for n in N. Applying this to l^-1 gives normality in closure(L) as well.

For g in P choose h with (g,h) in S. All choices belong to the same right coset hN: if (g,h),(g,h') are in S then (1,h^-1 h') is in S. Conversely multiplication by (1,n) preserves S. Thus g ↦ hN is well defined; multiplication of representatives proves it is a homomorphism P → L/N, and surjectivity follows from the definition of L.

The Hausdorff group closure(L)/N contains L/N densely. The latter, endowed with its subspace group topology, is a quotient of P as an abstract group. By hereditary non-topologizability it is discrete. A dense discrete subgroup of a Hausdorff group is the whole group: choose an open identity neighborhood U meeting the subgroup only at the identity. Density makes that singleton dense in U, so U is the singleton by T1. Translation now makes the ambient group discrete, and its dense subgroup must be all of it. Consequently L/N=closure(L)/N and L=closure(L), proving c-compactness.

The decisive compression is S ↦ (P,L,N) followed by the homomorphism P → L/N. It does not require a continuous choice of lifts. This is a direct reconstruction of the sufficient condition used in the cited article, credited there to Dikranjan–Uspenskij, Corollary 5.4.

### Product decoder

For c-compact G and compact K, a closed subgroup A of (G × K) × H projects first along G to a closed subgroup B of K × H (definition of c-compactness), then along K to a closed subset of H (ordinary compactness and the tube lemma). Hence G × K is c-compact. This is the special case of the published general product theorem also stated on the book's p.397.

### Exact answers

* m912: NO in ZFC. Take the infinite discrete group of Theorem 1.2(a); it is c-compact by the quotient decoder, but a discrete infinite space is not compact.
* m913: NO in ZFC. Take that group times the circle T. The product decoder proves c-compactness. It is nondiscrete, as its subspace {1} × T is nondiscrete. It is not compact, since its projection onto the infinite discrete group is continuous and onto. This settles the literal nondiscrete clause without any assertion about connected or indecomposable groups.
* m916: NO in ZFC to each of the four properties in Question 34. Theorem 1.2(a) refutes finiteness, (c) refutes finite generation, (b) refutes bounded exponent, and (d) refutes countability. All witnesses are c-compact with the discrete topology. These four properties share one draft marginal; count at most once.

m914, m915, m917, m918: no claim. The circle product supplies a convergent sequence and does not settle the universal minimality question or the three-space property. The group's torsion property is not contradicted by unbounded exponent.

## Family B — m861, m862 and m863

Source: Chapter 40, Question 5.5, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=396 . For a compact Hausdorff abelian group K, determinedness means restriction of continuous characters to each dense subgroup D is an isomorphism for the compact-open dual topologies. The question asks whether there exists a cardinal threshold k, whether it equals non(N), and whether it equals aleph_1.

External input: the ZFC metrization theorem of Hernández, Macario and Trigos-Arrieta (2008), Corollary 5.11, and the alternate proof in Dikranjan and Shakhmatov, *Quasi-convex density and determining subgroups of compact abelian groups*, arXiv:0807.3846v3, Corollary 2.6, https://arxiv.org/abs/0807.3846 . The converse, metrizable abelian groups are determined, is due to Chasco and Außenhofer, as recorded in that paper, Definition 1.7 discussion.

Here is a direct account of the countable-observer step behind the alternate proof. If a dense countable D determines a compact group K, its compact-open dual is discrete since the dual of K is discrete. A neighborhood isolating the zero character can be chosen using finitely many compact subsets of D and arc neighborhoods of zero; union the compact sets and shrink the arc. Thus a single compact C ⊆ D and arc U around zero satisfy {chi : chi(C) ⊆ U}={0}. The restriction map from the character group of K to C(C,T) is injective, since any character zero on C belongs to that singleton. Its image is discrete in the uniform topology: differences in an appropriate uniform neighborhood would be zero by the same condition. A countable compact Hausdorff space C is metrizable (separate each point from the other countably many points, then compactness gives a countable local base; a countable union of those bases is a countable base). C(C,T) is separable metrizable, for example as a subspace of separable C(C,C) under the uniform metric. A discrete subspace of a second-countable space is countable. Hence the dual of K is countable, and Pontryagin duality embeds K into a countable product of circles. K is metrizable. This proves the countable-observer step without the general weight estimate.

For the global reduction use the published structural quotient fact cited in the proof of Corollary 2.6: every nonmetrizable compact abelian K maps onto H^aleph_1, where H is the circle or a finite cyclic group of prime order. That quotient is nonmetrizable and separable by the Hewitt–Marczewski–Pondiczery theorem, since aleph_1 ≤ continuum. Determinedness passes to compact abelian quotients (Fact 1.8 in the same article). If K were determined, a countable dense subgroup of that quotient would determine it, contradicting the previous step. Together with Chasco–Außenhofer this establishes the cited threshold theorem. The quotient existence, permanence, Pontryagin duality and separability of the product are credited classical/published inputs; they are not formally reproved here.

### Exact cardinal answers

* m861: YES in ZFC. k=aleph_1, since for compact Hausdorff K, metrizability is equivalent to weight at most aleph_0.
* m863: YES in ZFC, k=aleph_1.
* m862: the proposed equality k=non(N) is equivalent to non(N)=aleph_1. For clarity the threshold is unique: the compact metrizable circle has countably infinite weight, while the compact group (Z/2Z)^aleph_1 has weight aleph_1 and is not metrizable. Thus a cardinal threshold must be strictly greater than aleph_0 and at most aleph_1. Under CH, non(N)=aleph_1. Under MA+not CH, non(N)=continuum>aleph_1, since all subsets of the reals of size below continuum are null. These are standard relatively consistent extensions of ZFC (assuming its consistency). So the equality is independent of ZFC, in the usual relative-consistency sense. Reference for the measure invariant: Gonzáles-Hernández et al., Comment. Math. Univ. Carolin. 48 (2007), 623–630, https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0704/gonzaher.pdf (discussion of CH and MA+not CH).

m859 and m860 concern products of determined groups beyond the compact case. The threshold theorem does not answer them. No count for either.

## Audit boundary

The six exact deductions have been checked against the draft and primary published theorem statements. No independent replay of the external group constructions, no Lean formalization of the cardinal or topological arguments, and no novelty claim. QuotientCore.lean passed audit 49475679681 at e9f054af1c3b2ffe79263346f3c5aa4468eb5d90 (warnings as errors; two algebraic declarations, propext and Quot.sound only). The local audit covers only the algebraic fiber step. The six decisions are now registered: m861–m863, m912 and m916 as external-only, m913 as a credited project transfer.
