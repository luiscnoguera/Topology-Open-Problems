# m1475 — Closed-graph cores and maximal Hausdorff cardinality

Chapter 63, draft p.678, Q2.5 ([original](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=688)). This strengthens the metric subcase in [M1475-Metric-Cardinals.md](../M1475-Metric-Cardinals.md) and reuses the fresh-point partition and label reflection of [m1474](../../solved/m1474/README.md). It is a written project theorem for a substantial class of ambient spaces, not an exhaustive answer for arbitrary spaces and posets.

## Theorem (ZFC)

Let X be Hausdorff of infinite weight lambda, and let kappa=2^lambda=|X|. For each A subset X of cardinality kappa, there exists a partition (A_i : i<kappa) of A with |A_i|=kappa, such that the union of A_i for i in I embeds homeomorphically into the union for i in J iff I subset J, for every I,J subset kappa. No regularity, metrizability, completeness, or regularity of kappa is required.

### 1. Countable-weight argument replaced by closed relations

For every closed relation R subset X times X define its core R* to consist of the pairs (x,y) in R such that (x,z) in R implies z=y, and (w,y) in R implies w=x. It is the graph of a partial injective function h_R, which need not be continuous or have a topologically definable domain. The following extension fact is all the diagonalization needs.

Let e:D -> E be a homeomorphism between arbitrary subspaces of X. Write G={(x,e(x)):x in D}, R=closure(G) in X times X. Then G subset R*. Indeed, fix x in D and y=e(x). For z distinct from y choose disjoint open neighborhoods V of y and W of z, using Hausdorffness. By continuity in the subspace D there is an ambient open neighborhood U of x with e[D intersect U] subset V. The open rectangle U times W misses G, hence misses its closure. Therefore (x,z) is not in R. Applying precisely the same argument to e^{-1} (and exchanging coordinates) shows that (w,y) is not in R for w distinct from x. Since G subset R, (x,y) belongs to R*. This proves the extension.

The product X times X has a base of cardinality at most lambda because lambda is infinite. Every open set is a union of basic opens; hence there are at most 2^lambda=kappa open sets and at most kappa closed relations. Consequently the family H={h_R : R closed} has cardinality at most kappa and contains a partial injection extending every homeomorphic embedding between arbitrary subspaces of X. The continuity of the extensions is immaterial. In particular no version of Lavrentiev's theorem is required.

### 2. Reuse the exact m1474 diagonalization

Well-order the requirements H times kappa and the size requirements kappa times kappa in an enumeration of length kappa. Assign labels i<kappa to points of A by recursion, never changing assigned labels. At stage beta<kappa at most two points have been assigned per earlier stage, so the set F of assigned points has cardinality <kappa, also at singular kappa. At a requirement (h,i) choose x in A outside F and h^{-1}(F) (inverse image only in the domain). Both forbidden sets have size <kappa, by injectivity. Assign x label i, and if h(x) exists and belongs to A, assign it label i too. If h(x)=x assign just once. At a size requirement assign a fresh point to its required label. After recursion assign remaining points label zero. Every label has kappa points; each pair (h,i) has a witness x in A_i for which h(x) is either undefined, outside A, or belongs to A_i.

For I subset J the inclusion is a homeomorphic embedding. If i in I minus J and an embedding e of the I-union into the J-union existed, the closure of its graph would furnish h in H extending e. Its witness x for (h,i) belongs to the domain of e, and h(x)=e(x) must lie in the J-union. The label property forces h(x) into A_i, contradiction. This is exactly the previously audited labelReflection mechanism of m1474; the newly needed bridge is the two-sided graph-core containment.

## Consequences

* For any infinite lambda with 2^lambda>c, the generalized Cantor cube 2^lambda is a ZFC example of size kappa>c and weight lambda. For instance lambda=c works by Cantor's theorem. Unlike the earlier metric construction, there is no need to select a special strong-limit cardinal.
* Every poset P that admits an order embedding in (P(kappa),subset) is realized in P(X) under homeomorphic embeddability. In particular all posets of size <=kappa (use principal downsets), and many of size 2^kappa, including the full powerset and an antichain of size 2^kappa. If P has a separating family of upward subsets of size <=kappa (for p not<=q some upward set contains p but not q), map p to the indices of sets containing p to obtain an exact order representation by inclusion. Conversely any inclusion representation gives such a separating family by coordinate membership. This supplies an intrinsic sufficient condition on the large posets in the stated class of X.
* The same realizations can use only subspaces of cardinality kappa: reserve one compulsory label, and identify the other labels with kappa.
* In particular, every full-cardinality principal ideal has maximum width 2^kappa. This sharpens the previously proved completely metrizable subcase.

## Limits and sources

The known 1999 theorem of McCluskey, McMaster and Watson on the powerset of the reals and the earlier paper of McCluskey–McMaster on continuum-like spaces are credited (see m1474 and the book references 33–35). The full earlier continuum-like paper was not retrieved, so no exhaustive novelty or priority claim. The two-sided closed-graph-core argument is a directly derived proof here.

Not every nontrivial space of cardinality kappa has such a representation, as the cofinite example in the previous note shows. Nor does P(kappa) under inclusion realize all posets of size 2^kappa: for example it has no strictly increasing well-ordered chain of length kappa^+, since each successor must add a distinct element. This is a limitation of the inclusion method only, not a proof that those chains cannot be realized by other subspaces of X. No claim of full m1475 closure or of m1471–m1473. P25 paused.

Lean audit scope: rectangular exclusion from closure, extraction of the two-sided single-fibre core and injectivity. Reuse m1474's existing audited label reflection; new audit [49173244200](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173244200) at [543e6ba](https://github.com/luiscnoguera/Topology-Open-Problems/commit/543e6ba25845b8309745f2ae88833cff98aa93eb) passed both jobs. `openRectangleAvoidsClosure` and `coreContains` use only the three standard axioms; `coreFunctional` and `coreInjective` have no axioms. The detector replay of `rectangleClosedComplement` also passed. The full cardinal recursion remains a written proof.

## Network refinement

The same proof applies with network cardinality lambda in place of weight: products of network members form a network for X squared of size at most lambda, and each open set is a union of network members. Consequently the number of closed relations is at most 2^lambda, the sole counting hypothesis. The stronger criterion and direct continuous-subspace graph-uniqueness kernel are archived in [NetworkRefinement.md](NetworkRefinement.md). The first direct kernel audit passed four declarations, but its automatic detector probe abstained. The [focused retry 49173436793](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173436793) at `8bed316ce368087ab4a312a690152bc70795b08c` passed both jobs. After supplying the closed-superset premise, the detector returned `closure_minimal h hB` for `graphClosureExclusion`; the term compiled independently. This does not certify the original unsplit automatic probe or the cardinal recursion. The separate graph-core audit above passed both jobs.
