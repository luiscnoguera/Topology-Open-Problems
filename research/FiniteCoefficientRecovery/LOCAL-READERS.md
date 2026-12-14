# Countable local coefficient systems and arbitrary products

Luis Noguera, 2026-12-14. Written extension of the m1224 sufficient class; no general closure. The rank finiteness kernel in RankCore.lean passed audit 49413984580 (c0615f728e72a4dd55043c480e323141684cbf92).

## 1. Constructing readers rather than assuming them

Let X be nonempty Tychonoff and suppose Cp(X) is separable. Choose a dense sequence d_n of continuous real functions and a basepoint a. Start with e_0=1 and l_0=delta_a. At any finite stage there are biorthogonal e_i,l_i with the readers finite linear combinations of evaluations. For the next dense function d_n put
    h=d_n-sum_i l_i(d_n)e_i.
If h=0, d_n is already in the span. Otherwise choose t in X with h(t)≠0 and append
    e_new=h,
    l_new=(delta_t-sum_i e_i(t) l_i)/h(t).
All old readers vanish on h. The new reader vanishes on all old basis functions and equals 1 on h. Hence the extended system is biorthogonal. It still includes 1 and the reader delta_a, so all other basis functions vanish at a and all other readers annihilate 1. Every d_n is in the span after its stage, proving density. The construction needs neither a Banach basis nor norm convergence nor any predetermined infinite biorthogonal system. If it terminates, the finite span is already dense.

More generally this construction works for any Hausdorff locally convex space with a countable dense linear span, using a continuous linear functional detecting the nonzero residual in place of delta_t (Hahn–Banach separation). For Cp(X) a single point evaluation suffices, and the readers retain their finite-point form.

## 2. Arbitrary products and sums

For any family (X_i) of nonempty Tychonoff spaces with each Cp(X_i) separable, choose the normalized countable systems of section 1. The finite tensor argument in README.md, section 3, applies verbatim: each tensor has finite support, its reader is a finite linear combination of product-point evaluations with all other coordinates at their basepoints, and the tensors separate every finite sample by interpolation. Rational finite span is dense and the rank theorem proves it hereditarily metacompact.

The compactness assumption in the earlier presentation of the tensor lemma is not needed: finite interpolation in the dense real span holds for every Tychonoff factor, and all operations on finite tensor products are continuous. Thus the statement also holds for mixed products of the original ordinal, Cantor and one-point compactification factors and arbitrary factors with separable Cp.

For disjoint topological sums, Cp(disjoint union X_i) is the product of Cp(X_i). Place the factor basis functions on their own summand and zero on every other summand, with coefficient readers supported there. The finite-support real span is dense in the product. The rank lemma then gives a dense hereditarily metacompact rational span. Consequently any finite combination, or arbitrary product/sum of spaces already carrying a normalized dense system of finite-point readers, is covered (for sums normalize the new system at a basepoint if another product is desired: use the constant 1 in place of the basepoint summand's constant only when the remaining readers are adjusted; in an infinite sum this naive replacement need not preserve the dense-span property, so no unrestricted iterated normalization claim is made). Empty X has singleton Cp and is harmless.

For arbitrary Tychonoff X, a dense global system of finite-point readers is NOT shown. Every Tychonoff space embeds into a product of lines, but restriction of tensor polynomials to a subspace can destroy their linear independence and the observability of coefficients (the point samples used by readers may leave the subspace). For example, restricting two coordinate functions to the diagonal of R² makes them equal. Thus this result does not settle m1224 in full. It does prove an extensive class without assuming global biorthogonality in the product.

## Status

m1234's written ordinal argument and rank kernel are ready for a scoped audit record; the new general product/sum statements are written topology and algebra, not end-to-end Lean. m1224 remains partial. No claim of priority for this standard finite-dimensional biorthogonal extension method.
