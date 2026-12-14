# A Boolean lattice inside an interval of uniformities (strengthening m1500)

Luis Noguera — 2026-12-14. Supplement to EVEN-WALKS.md. This is not an additional marginal or priority claim.

Use the disjoint union X of G_k (k>=3) and R_n,S_n of the main proof. For a set J of component indices define R_(n,J) by requiring short even walks in G_k when k belongs to J, and short walks of arbitrary parity otherwise. Include the full diagonal and no non-diagonal intercomponent pairs. Let V_J be the uniformity with base R_(n,J) intersect E_pi over all finite partitions pi.

The square axiom is inherited componentwise from R and S, so this is a uniformity. U=V_empty and V=V_all. Every V_J belongs to the interval [U,V], and by the m1500 argument every quasi-uniformity in this interval is symmetric.

## Exact comparison

V_J subset V_K iff J minus K is finite.

If J minus K is finite, its components have finitely many vertices in total. For each basic V_J entourage, refine its partition so each vertex of these exceptional components is a singleton. The corresponding V_K basic entourage is contained in the given V_J entourage: outside the exceptions, every component where V_J requires even walks also has that requirement in V_K. On exceptions only diagonal pairs remain. Thus V_J subset V_K.

If J minus K is infinite, the relation R_(1,J) belongs to V_J but not V_K. Given any n and partition pi with r blocks, choose k in J minus K with k>r and k>=max(3,2^n), possible because that difference is an infinite set of natural numbers. Some original edge of G_k is monochromatic for pi. Its length-one walk qualifies for the V_K basic entourage. It does not belong to R_(1,J), since G_k has girth >k and no even walk of length <=k/2 can connect adjacent vertices. Thus no V_K basic entourage lies inside R_(1,J).

Consequently J modulo finite symmetric difference maps injectively to V_J, preserving and reflecting order.

## Both lattice operations

For each fixed n the defining relations satisfy
  R_(n,J) intersect R_(n,K) = R_(n,J union K);
  R_(n,J) union R_(n,K) = R_(n,J intersect K).
Indeed in a component these are just intersection or union of one of the two nested relations S_n subset R_n; the diagonal is common.

The join of two quasi-uniformities has base intersections of their basic entourages. A common larger n and common refined partition can be chosen for any pair of basic entourages, so the first identity gives V_J vee V_K = V_(J union K).

For the meet, if an entourage R belongs to both V_J and V_K, choose basic entourages in each contained in R and refine to a common n and partition pi. Their union remains contained in R; by the second identity this union equals the corresponding basic entourage for V_(J intersect K). Thus the set-theoretic intersection of the two filters equals V_(J intersect K), already a uniformity, hence equals their infimum in q(X). The reverse inclusion follows from monotonicity. This explicitly checks the meet instead of assuming arbitrary filter intersections are quasi-uniformities.

Therefore [U,V] contains a sublattice isomorphic to P(N)/Fin (after identifying the indices k>=3 with N). In particular it contains continuum many distinct uniformities, because an almost-disjoint family of infinite subsets of N indexed by binary sequences is obtained from the finite initial segments of those sequences, and any two such sets differ infinitely. Every quasi-uniformity between the same endpoints remains symmetric by the published Corollary 10 used in EVEN-WALKS.md.

The graph theorem, the symmetry implication and the shared parity mechanism are the same as in the main proof. This stronger interval statement is written; it is not an additional book question.
