# Maximum count from chains of partition kernels modulo an ultrafilter

Luis Noguera — 2026-12-14. Partial m1496. This builds on ComplementRefutation/PARTITION-PROFILES.md and ComplementObstructions/RK-CHAINS.md. The latter requires coherence of ascending RK maps; here we need only a chain of partition classes modulo F, and construct exactly nested representatives at countable length. It also gives bounds from longer exactly nested chains. No historical priority claim.

## 1. Countable chains of partitions

Let F be a free ultrafilter on X and let L_F be its partition semilattice: for equivalences E,G, write E<=_F G if some A in F satisfies E restricted to A² subset G; identify equivalent representatives. Suppose L_F contains an infinite chain. Every infinite totally ordered set contains a countably infinite increasing or decreasing sequence (choose distinct elements, then apply the infinite Ramsey theorem to their pairwise comparison with the enumeration order). Thus select a sequence of strictly ordered partition classes.

We can arrange representatives E_n nested on all of X, not merely modulo F.

For a descending sequence take representative F_(n+1) of the next class and put E_(n+1)=E_n intersect F_(n+1). On a large set where F_(n+1) refines E_n this equals F_(n+1), so it is the correct representative.

For an ascending sequence, choose a representative G of the next class and A in F with E_n restricted to A² subset G. Each E_n-class meeting A has its A-part inside exactly one G-class restricted to A. For each class of G restricted to A, merge all E_n-classes that meet that class. Leave E_n-classes not meeting A intact. These merged sets are disjoint and cover X, and the resulting equivalence E_(n+1) contains E_n. Its restriction to A² is exactly G restricted to A². Hence it represents the desired next class. Recursion gives exact nestedness; the strictness modulo F is retained.

For each adjacent pair of strict classes, the difference between their larger and smaller representatives meets A² for every A in F. Otherwise they would coincide on a large set, contradicting strictness.

## 2. Convex order and labels

For any linearly nested collection of equivalences, there is a total order on X in which every equivalence class is convex. To see this, use compactness of {0,1}^{X×X}, with coordinates describing a strict order. The axioms of a strict total order and each convexity requirement for triples are closed finite-coordinate constraints. Any finite set of such constraints involves only finitely many equivalence levels. A finite chain of partitions admits a compatible total order by successively ordering subblocks inside larger blocks and ordering the finest blocks internally. Thus the constraints have the finite intersection property, and compactness supplies one common total order.

In the increasing case restrict to strictly increasing pairs first becoming equivalent at a level n+1 (not equivalent at n). Label them n. For x<y<z with two such adjacent pairs, convexity at each level gives
   E_m(x,z) iff E_m(x,y) and E_m(y,z).
Hence the endpoint first agreement is the maximum of the two first agreements, so its label is the maximum of the two adjacent labels. It remains inside the restricted pair relation. Every label is attained in every F-member by strictness (orient the distinct endpoints increasingly).

In the decreasing case restrict to increasing pairs whose first disagreement is at a level n+1. The same convexity equivalence gives the minimum law for first disagreement. Again every label occurs on every F-member.

For each ultrafilter v on the label set N, impose both vertex marginals F, the restricted pair relation, and label pushforward v. This has FIP: intersect the F-members, choose a label in the intersection of v-members, then find a pair of that label. The corresponding compact Stone family, adjoined to the diagonal clopen, is admissible under joint composition by the max/min law (if both labels lie in a v-member, so does the endpoint label). Distinct v give disjoint off-diagonal parts. Compactness and Zorn yield a minimal admissible component in each. Thus N(F)>=2^(2^aleph_0), with equality when X is countable (or F has countable support).

Therefore any free ultrafilter on a countable set with an infinite chain in L_F has maximum anti-atom count. This strengthens the finite-chain lower bounds and does not require preselected coherent RK projections. It does not establish that every infinite partition semilattice has an infinite chain: an infinite antichain of bounded height is a separate possibility.

## 3. Transfinite exactly nested chains

Let lambda be an infinite cardinal and suppose a sequence (E_alpha)_(alpha<lambda) of equivalences is exactly nested (all increasing, or all decreasing), and every adjacent pair is strict modulo F. The convex-order compactness argument works at this cardinality. For increasing chains use pairs whose first agreement occurs at a successor alpha+1, and label by alpha; for decreasing chains use pairs whose first disagreement occurs at alpha+1. The maximum or minimum law is still valid for these successor levels, even if other pairs first change at limit ordinals, which are excluded. Each alpha<lambda has alpha+1<lambda and is attained on every F-member by strictness. The same label-ultrafilter construction now uses all ultrafilters on lambda and proves
    N(F)>=2^(2^lambda).
In particular if lambda is the support cardinal of F, the upper bound from the number of filters on that support squared gives equality.

We do not assert that an arbitrary uncountable chain modulo F can be made exactly nested at all limit stages. The countable representative construction uses successor recursion only; the transfinite statement explicitly assumes exactly nested representatives. The argument uses the existing convex label and compactness machinery and is written, not end-to-end Lean formalized. No marginal count changes.
