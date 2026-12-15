# The partition semilattice embeds into anti-atom profiles

Luis Noguera — 2026-12-14. Partial m1496, Chapter 64 Q1. Let F be any free ultrafilter on an infinite set X. We establish a necessary combinatorial condition for a finite anti-atom count and general lower bounds via partition profiles. We use the project's Stone joint composition theorem in solved/derived/StoneEdgeComposition/README.md and RK comparison in research/ComplementGlobal/RK-COUNT.md. No historical priority claim. The original question asks for the exact number for arbitrary F; this is not yet that classification.

Fix a total order on X. Let K_F be the compact space of off-diagonal edge ultrafilters with both marginals F, and M the set of inclusion-minimal nonempty closed off-diagonal components C with D union C admissible under joint composition. Every such C is contained entirely in one strict orientation of X, as intersecting with an orientation and adjoining D preserves admissibility. Reversal exchanges the two orientations bijectively. Write M_+ for the increasing components; hence N(F)=2|M_+| in cardinal arithmetic.

## 1. The partition semilattice

For equivalence relations E,G on X put E <=_F G iff there is A in F such that E intersect A² is contained in G. Identify E and G if both inequalities hold (equivalently their restrictions coincide on some F-member, by intersection). This gives a partially ordered set L_F of equivalence classes of partitions. The intersection of representatives defines its meet: it respects equivalence of representatives, and the lower-bound and greatest-lower-bound properties follow by intersecting the finitely many large sets. Its least and greatest elements are the diagonal and full relation classes.

For an equivalence E define
  Phi(E)={C in M_+: C subset [E]}.
Here [E] denotes the Stone clopen of edge ultrafilters containing E. For every minimal component C, either C subset [E] or C intersect [E] is empty. Indeed intersect D union C with [E], an admissible closed set since E is a preorder; if the intersection has an off-diagonal point, minimality forces equality. Thus equality of E-status is uniform across a minimal component.

**Theorem.** Phi induces an order embedding L_F -> P(M_+) that preserves zero, one and binary meets.

If E <=_F G then for every coupling p of F with itself, p contains A² and hence E in p implies G in p. Thus Phi(E) subset Phi(G), so Phi descends to L_F. It preserves meets because [E intersect G]=[E] intersect [G], and preserves the endpoints because all components are off diagonal and every ultrafilter contains the full relation.

For the converse suppose E is not <=_F G. Then E minus G meets A² for every A in F. Fix any total order on the quotient X/G. For pairs in E minus G exactly one of the two directions in this order holds. As E and G are symmetric relations, the relation L of E-edges increasing strictly in that quotient order meets A² for every A in F. The family of constraints L in p and both marginals F therefore has FIP; extend it to an edge ultrafilter. The corresponding compact family of couplings is nonempty and off diagonal. The relation L is transitive because E is an equivalence and strict increase in the G-quotient is transitive. Thus adjoining D makes that compact family admissible. By compactness and Zorn it contains a minimal component C (the intersection of a decreasing chain of nonempty compact off-diagonal sets remains nonempty and admissibility is preserved by intersections). Every point of C contains E and omits G. If C has decreasing orientation in the fixed ground order, reverse it; since E and G are symmetric, this preserves both statuses and yields C in M_+. Hence C belongs to Phi(E) minus Phi(G), proving order reflection.

In particular, if N(F)=2m is finite then
    |L_F| <= 2^m,
and L_F has no strict chain of more than m+1 elements. This bounds the number of distinct *partition kernels modulo F*, not merely the number of Rudin–Keisler image types. In particular a finite anti-atom count forces the entire partition semilattice to be finite. The count 2 gives only the trivial partition classes, a direct alternative characterization of selectivity on N. If N(F)=4 then there are at most four partition classes, with height at most three. These are necessary conditions, not converses.

## 2. Finite families of partitions and pattern lower bounds

Let E_1,...,E_n be equivalences. For a vector b in {0,1}^n call b realizable if every A in F contains two distinct points x,y such that E_i(x,y) holds exactly when b_i=1. Then
    |M_+| >= number of realizable b.
Proof: impose E_i for each 1-coordinate, and a fixed strict order on the quotient X/E_i for each 0-coordinate. The latter direction can be chosen *jointly* as follows. Extend the realizable constraints with both marginals F to an off-diagonal edge ultrafilter p by FIP. Each 0-coordinate is decided by p in one of the two strict orientations. Also decide the ground orientation of p. Intersect all these finitely many transitive relations (including the ground orientation). This intersection is transitive, supported off diagonal, and belongs to p. The compact family of couplings supported on it, adjoined to D, is admissible. Take a minimal component in it, reversing if the ground orientation is decreasing. Every component so obtained has precisely the original equality pattern b (reversal does not change it). Distinct b give disjoint sets of components. This proves the bound.

For example, take maps f,g from X with free images, whose kernels E,G are incomparable modulo F. The patterns (1,0) and (0,1) are realizable by order incomparability. Pattern (0,0) is realizable: for any x in A in F, the sets avoiding its f-fibre and its g-fibre belong to F, since both images are free, so choose y in their intersection with A. Pattern (1,1) is realizable if the joint map (f,g) is not injective on any F-member. Consequently N(F)>=6, and N(F)>=8 in the latter case. In particular if N(F)=4 then two incomparable kernel partitions with free images cannot occur, even if those images are isomorphic as ultrafilters. This strengthens the earlier RK-chain lower bound.

The proof extends from Boolean equality patterns to full sign patterns for any family of maps into linearly ordered sets. Every attainable sign profile (including the orientation of the ground set) determines a nonempty compact admissible off-diagonal family by imposing the respective transitive relations coordinatewise; arbitrary intersections preserve admissibility. Distinct sign profiles give disjoint families and hence different anti-atoms. The space of sign profiles is an explicit compact image of K_F in a product of finite discrete spaces. This yields a cardinal lower bound, but we do not assert that it always equals N(F): multiple minimal components could lie in a single full profile.

## 3. Obstruction to a premature classification

The semilattice theorem shows that finite counts are controlled by more data than a chain of RK types: two kernels inducing isomorphic image ultrafilters can be incomparable modulo F. The existence of infinitely many distinct partition kernels alone does not establish the maximal cardinal count by this argument (the target power set bound only implies that N(F) is infinite). In particular, this does not remove the coherence qualification on ascending RK chains in the earlier manuscript. Nor does it prove that every infinite N(F) is maximal. Those are open steps.

The proofs above are written. The elementary relation and profile-embedding kernels are formalized separately; the full Stone/ultrafilter compactness proof is not claimed formalized end to end. No marginal count changes.
