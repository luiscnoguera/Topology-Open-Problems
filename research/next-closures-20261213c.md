# Closure pass — 2026-12-13 (c)

Base 749e1526f362b3637a7f2155132cf6d7eb3ab1cc. P25 paused; m1411 and m1414 not reopened. The ledger, partial index and previous pass were read.

## External decisions

- [m1004](../solved/m1004/README.md): Negative in ZFC: an isometry has no n-th root for any integer n > 1. J. Melleray, Some geometric and dynamical properties of the Urysohn space, Topology and its Applications 155 (2008), 1531–1560, Theorem 5.3.
- [m1005](../solved/m1005/README.md): Affirmative in ZFC: a generic closed cyclic subgroup of Iso(U) is minimally almost periodic. J. Melleray and T. Tsankov, Generic representations of abelian groups and extreme amenability, Israel Journal of Mathematics 198 (2013), Theorems 1.4 and 6.3.
- [m1006](../solved/m1006/README.md): Affirmative in ZFC: a generic closed cyclic subgroup of Iso(U) is extremely amenable. J. Melleray and T. Tsankov, Generic representations of abelian groups and extreme amenability, Israel Journal of Mathematics 198 (2013), Theorems 1.4 and 6.3.
- [m1025](../solved/m1025/README.md): Affirmative in ZFC. L. Nguyen Van Thé and N. W. Sauer, The Urysohn sphere is oscillation stable, Geometric and Functional Analysis 19 (2009), 536–557, Theorem 1.
- [m1026](../solved/m1026/README.md): Affirmative in ZFC for every integer n >= 4 (in fact every positive n). L. Nguyen Van Thé and N. W. Sauer, The Urysohn sphere is oscillation stable, Geometric and Functional Analysis 19 (2009), 536–557, Theorem 2.

## Unclosed obligations (not counted)

- m1412, Ch.60 Q3.7, p.655: find Tychonoff AM factors whose product has a closure point inaccessible by *any metrizable subset*; Murtinova's 2006 CH non-discretely-generated product (DOI 10.1016/j.topol.2005.11.014) only excludes discrete witnesses. The independent free-group-on-metric-space route still needs an explicit non-AM subset; failure of countable tightness or k-space structure does not imply failure of AM.
- P48/m47: given a normal or countably paracompact Psi-space, select one subset of N meeting every prescribed tail and meeting each branch only finitely; neither normal two-family separation nor countable layer refinement ensures this simultaneous selection. The P49 delta-set score proof is for the restricted Niemytzki plane, not arbitrary almost disjoint families.
- P1010/m1402: obtain a general norm-controlled comparison of extension constants; the certified finite strict inequality only rules out equality. Linearizing scalar functions as signed pseudometrics needs a uniformly bounded decomposition into pseudometrics, while extension by positive measure kernels requires positivity not supplied by an arbitrary linear Lipschitz extension.
- m95, Ch.4 Problem 13: turn the sigma-compact-finite weak base into countably many open neighborhoods with singleton intersection or a k-semistratification; compact-finite selections do not control higher sequential closures. No exact published theorem with all hypotheses checked.
- P60/m59: the previously recorded simultaneous Scott-family separation gap remains; scalar separation requires complete regularity rather than just regularity. P61 proof caveat unchanged.
- m1310: Pol–Pol (2018), §5, DOI 10.1007/s00605-018-1157-z, shows non-Borel zero-dimensional closed-set family for a Polish example. The complete descriptive-complexity question for all n and all Polish X is not counted from this example.

No new own closure, so no Lean audit claimed for this pass. Five external entries added without reconstruction.
