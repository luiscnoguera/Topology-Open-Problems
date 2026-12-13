# m1154 · Universal C(K) spaces

[Chapter 52 Q6, p. 569](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=579). Does ZFC prove that some compact K of weight at most continuum has C(K) isomorphically universal for Banach spaces of density at most continuum?

**No, relative to consistency of ZFC.** [Brech–Koszmider](https://doi.org/10.1007/s11856-011-0183-5), Theorem 1.3, give a model with no universal Banach space of density continuum. A C(K) as proposed would have density at most continuum: from a base of that size choose continuous separators for pairs of basic opens with disjoint closures, then take the rational algebra with constants and apply Stone–Weierstrass. Universality forces density at least continuum by embedding a Hilbert space with that density. Thus Theorem 1.3 applies.

Conversely under CH use K = ω*, whose clopen base has size at most continuum. Theorem 1.2 in the same paper recalls the isometric universality of ℓ∞/c₀ there. Hence the existence statement is independent. The negative direction needs a model excluding **all** universal targets. The example of m1152 alone would not suffice. Published answer, no Lean claim.
