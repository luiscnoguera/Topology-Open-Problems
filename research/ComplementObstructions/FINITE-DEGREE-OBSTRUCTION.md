# Finite pair Ramsey degree excludes nontransitive anti-atoms

Luis Noguera — 2026-12-14. Partial m1496, supplement to m1497. Let F be a free ultrafilter on X and K_F the compact space of all off-diagonal edge ultrafilters with both marginals F. Use the Stone edge calculus from solved/derived/StoneEdgeComposition. The finite-degree equivalence from research/RamseyComplement/FINITE-DEGREE.md shows that K_F has 2d points iff the pair Ramsey degree of F is finite d (split by a total orientation). No historical priority claim.

**Theorem.** If a minimal nonempty admissible off-diagonal component C of K_F is relatively open in K_F, then the corresponding quasi-uniform anti-atom has a transitive base. In particular, every anti-atom finer than U_(F,F) for an ultrafilter of finite pair Ramsey degree is transitive. A nontransitive anti-atom from m1497 necessarily has an associated free ultrafilter of infinite pair Ramsey degree.

Proof. Let U_C be the filter of reflexive entourages whose Stone clopen contains D union C. For any R in U_C choose a clopen [B] in beta(X²) with C subset [B], [B] intersect K_F=C, B subset R minus Delta. This is possible: C is compact and open in K_F, so the disjoint closed sets C and K_F minus C can be separated by a clopen of the zero-dimensional compact Hausdorff Stone space; intersect the separating clopen with [R minus Delta]. We prove some A in F makes the relation
    T=Delta union (B intersect A²)
transitive. Every such T belongs to U_C and is contained in R.

If no A works, each A contains x,y,z with (x,y),(y,z) in B and (x,z) outside B union Delta. Indeed a failure of transitivity cannot use a diagonal edge, and its endpoints remain in A. The family of the fixed bad-triple constraint together with A³ for all A in F has FIP. Extend to an ultrafilter W on X³. Its three vertex marginals equal F. Its two adjacent projections belong to K_F intersect [B]=C because B omits Delta, and its endpoint lies outside D union [B]. This violates admissibility of D union C. Therefore a suitable A exists, and such preorders refine every R in U_C. This is a transitive base.

For the last assertion, a proximally nondiscrete anti-atom has transitive base by the published de Jager–Künzi classification (2006). Any nontransitive anti-atom is therefore proximally discrete and its two associated marginal ultrafilters are equal; they must be free, since a principal equal pair has no off-diagonal coupling. If that ultrafilter had finite pair Ramsey degree, K_F would be finite, every subset relatively open, and the theorem would give transitivity, contradiction.

This theorem excludes a whole finite-type class from searches for nontransitive anti-atoms. The converse (infinite pair degree forces a nontransitive anti-atom) is not established. It is not a complete anti-atom count.
