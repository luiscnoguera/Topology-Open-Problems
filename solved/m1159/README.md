# m1159 and m1160 — Random sign blocks for the general Grothendieck number

**Visual proof**

- [m1159: Random signs separate gr and ncs](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/2b664eb68e37e522c296e05aee1608ddf2f33683/media/proof-series/m1159-visual-proof.mp4)


Luis Noguera research program. Chapter 52, Question 10(b),(c), draft p.571, [PDF page 581](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=581). The book defines gr using arbitrary infinite compact Hausdorff K, not only Stone spaces. Let ncs be the least infinite weight of a compact Hausdorff space without a nontrivial convergent sequence.

**Both equalities are independent relative to consistency of ZFC.** In particular neither is a theorem of ZFC. The following direct random-block argument proves cov(N) ≤ gr in the book's general definition.

## Proof

Let K be infinite compact Hausdorff with density(C(K)) < cov(N), and choose a norm-dense family D in C(K) of that cardinality. Choose pairwise disjoint finite sets B_n of n² distinct points of K, for n≥1. On the countable product probability space of independent fair signs ε_x indexed by the union of B_n put
    μ_n = (1/n²) sum_{x∈B_n} ε_x δ_x.
For each configuration the measure has variation norm exactly 1 by distinctness of the points. For any fixed real continuous f, the expectation of |μ_n(f)|² equals (1/n⁴) sum_{x∈B_n} |f(x)|², since all off-diagonal sign correlations vanish. This is at most ||f||²/n². For each positive integer k, Chebyshev's inequality bounds P(|μ_n(f)|≥1/k) by k²||f||²/n². The series in n converges. By the first Borel–Cantelli lemma and countable intersection over k, the set of configurations for which μ_n(f) fails to tend to zero is null. This does not require independence between the events for different n.

The countable fair-sign product is measure-isomorphic modulo null sets to the Lebesgue unit interval (binary expansion, except a countable ambiguity). Its null ideal has covering number cov(N). Since |D|<cov(N), the union of exceptional null sets for f∈D cannot cover the sign space. Choose a configuration outside that union. Uniform norm bound 1 and norm density give μ_n(f)→0 for all continuous f: approximate f by a member of D within ε/2, then bound the two terms by ε/2 each.

On the other hand define g to equal ε_x at every x in the union of the disjoint B_n, and zero elsewhere. This bounded Borel function is well-defined since singletons of a Hausdorff space are closed and the union is countable. Integration against g is a continuous linear functional on M(K)=C(K)* of norm at most 1, and its value on each μ_n is exactly 1. Thus μ_n is weak-star null but not weakly null. C(K) cannot be Grothendieck. This proves the bound.

## Recover the exact book questions

Take the standard model obtained by adding ω₂ random reals over a model of GCH. There p=ω₁ (since p≤d=ω₁, the forcing is ω^ω-bounding), and cov(N)=c=ω₂. Hence gr=c, using the bound just proved and the upper bound from C(βN)=ℓ∞, a Grothendieck space of density c.

Dow–Fremlin, *Compact sets without converging sequences in the random real model*, Acta Math. Univ. Comenianae 76 (2007), 161–171, give an infinite compact Hausdorff space of weight ω₁ without nontrivial convergent sequences in this same random model. Thus ncs=ω₁; the opposite lower bound follows because infinite compact metrizable spaces have nontrivial convergent sequences. Consequently ncs<gr and p<gr in this model, disproving both proposed ZFC equalities.

Under CH the book's inequalities p≤ncs≤gr≤c give equality throughout, since p is uncountable. Thus both equalities are relatively independent. No claim of a new forcing model.

## Credit and scope

Sobota–Zdomskyy, *Convergence of measures after adding a real*, Arch. Math. Logic 63 (2024), 135–162, DOI 10.1007/s00153-023-00888-0, Corollary 5.5, prove the related separation for Boolean algebras, using the random model. Their gr in that paper is the least size of an infinite Boolean algebra with the property. Our direct proof addresses arbitrary compact Hausdorff K without assuming a clopen base or importing a lower bound for Boolean gr as a lower bound for the book's general gr. Kąkol–Sobota–Zdomskyy, *The Josefson–Nissenzweig theorem, Grothendieck property, and finitely supported measures on compact spaces*, arXiv:2009.07552, give context for finitely supported witnesses. Brech's paper on density of Grothendieck C(K) spaces (arXiv:1005.3524) is also relevant. The random-sign argument is supplied here in full; priority and whether this lower bound/proof already appears elsewhere are not asserted. Credit the classical measure/probability and set-theoretic inputs, including Dow–Fremlin's construction.

Lean scope: M1159RandomBlocks.lean attempts four algebraic/analytic core declarations: diagonal moment cancellation given correlations, variance bound, sign witness normalization, and recovery on the whole domain from dense convergence. Chebyshev, Borel–Cantelli, the covering-number argument, Riesz representation, and forcing inputs are written dependencies, not formalized in this file. [Strict audit 49203743056](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49203743056) passed at source commit 1bfb9c8dd0d7be67e10b65ca72114afb7217be54 for diagonal_second_moment, normalized_variance, sign_witness and recover_all, only standard axioms. This is a complete written answer with partial formal verification, not a Lean formalization of independence.


Further source comparison: Sobota–Zdomskyy explicitly use random-sign sums in their Theorem 4.6 and subsequent corollary, so credit the method itself, not only the Boolean result. The direct application to continuous functions with cov(N) and the written answer to the general compact version are the project reconstruction. No claim that the bound is new.
