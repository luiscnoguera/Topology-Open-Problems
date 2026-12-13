# m1140 · The boundary problem

[Chapter 50 Q7.1, p. 552](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=562). If a norm bounded subset A of a Banach space is compact for pointwise convergence on a boundary B in the dual unit ball, is it weakly compact?

**Yes.** H. Pfitzner, [Boundaries for Banach spaces determine weak compactness](https://arxiv.org/abs/0807.2810), Theorem 6, gives exactly this conclusion for a boundary in the real dual sphere. For a nonzero space retain only the norm-one members of B: every functional attaining the norm of a nonzero vector has norm one. Dropping coordinates preserves compactness. The zero space is immediate. In the complex convention take real parts on the underlying real space, since real parts of complex linear functionals give the real dual and the real and complex weak topologies coincide. This uses the book's exact norm attainment convention.

Literature answer. No convexity, separability or exclusion of ℓ₁ is needed. No Lean claim.
