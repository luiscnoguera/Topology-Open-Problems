# Closure pass e — 2026-12-13

Base c9b5954f7a12fcdcddbc4f10c2eb00a924bb025a. Previous m1585 audited and integrated; m334 and m1586 external. P25 remains paused.

## Exact external matches

- [m218](../solved/m218/README.md): Independent relative to ZFC consistency; existence under CH, nonexistence in the Laver model. A. W. Miller and B. Tsaban, Point-cofinite covers in the Laver model, Proc. Amer. Math. Soc. 138 (2010), Theorems 2.3 and 3.6.
- [m230](../solved/m230/README.md): Independent for sets of reals, relative to ZFC consistency. S. Bardyla, J. Šupina and L. Zdomskyy, Ideal approach to convergence in functional spaces, Trans. Amer. Math. Soc. 376 (2023), 8495–8528, Theorem 3.1.
- [m231](../solved/m231/README.md): Affirmative in ZFC. F. Jordan, as credited in T. Orenshtein and B. Tsaban, Linear σ-additivity and some applications, Trans. Amer. Math. Soc. 363 (2011), 3621–3637, Theorem 2.8.
- [m234](../solved/m234/README.md): Affirmative in ZFC. T. Orenshtein and B. Tsaban, Linear σ-additivity and some applications, Trans. Amer. Math. Soc. 363 (2011), 3621–3637, Corollary 2.4.
- [m235](../solved/m235/README.md): Affirmative in ZFC. T. Orenshtein and B. Tsaban, Linear σ-additivity and some applications, Trans. Amer. Math. Soc. 363 (2011), 3621–3637, Corollary 2.4.

## Unclosed / excluded routes

- m1580: Ge–Lin 2007 Example 3.1 excludes the strong (convergent-sequence lift) version. The book explicitly uses the weaker compact-lift definition; exclusion of the strong version is insufficient. Need a counterexample to compact-lift π-image representation or a reconstruction theorem for it.
- m1587: the compact-exhaustion method of m1585 directly handles a Hausdorff source with a countable compact exhaustion whose interiors cover it. For a continuous closed surjection f, the labels B of noncompact fibres have finite intersection with every compact image f[K_n]: otherwise choose distinct labels y_j in one compact image and points in their fibres outside K_j. The points form a closed discrete set all of whose subsets are closed; closedness of f makes their labels closed discrete, contradicting compactness of the image. Since the interiors exhaust X, every subset of B then has closed inverse image (check on each K_n), hence is closed. This is a written partial transfer only. The missing step is a suitable selection stratification over an arbitrary semi-stratifiable base of the perfect map, without the countable compact exhaustion hypothesis.
- m1413: the evaluation embedding used in m1411 can place the non-AM nodec space in a product of circles indexed by at most continuum many continuous [0,1]-valued functions. Such a torus admits a dense cyclic subgroup by Kronecker's theorem and rationally independent angles. Thus monothetic compact groups need not be AM. This does not answer the requested characterization of monothetic AM/AD groups; no count.
- m1583 and m1584 were already registered; no duplicate. No new project closure or Lean certification in this pass.
