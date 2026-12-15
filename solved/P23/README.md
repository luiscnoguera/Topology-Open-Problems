# P23 — Ranked split-interval Scott domain for the irrational Sorgenfrey line

**Visual proof**

- [m22 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/56cdb5471b65d49c844885f74138968b841286fa/media/proof-series/m22-visual-proof.mp4)

## Original question, status and prior art

H. Bennett and D. Lutzer, *Selected ordered space problems*, in E. Pearl (ed.), *Open Problems in Topology II*, Elsevier 2007, printed p.5, Question 14, marginal 23. The [printed edition](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=18) page image was checked (PDF index 17). The question is whether the irrationals with the subspace topology of the Sorgenfrey line are Scott-domain representable. The draft numbering differs; use 23, not 22 or 1022.

**Answer: yes, in ZFC (written proof; endpoint-retention core formally verified).** In fact every dense Euclidean G-delta subset A of R, with the lower-limit topology induced by the Sorgenfrey line, is Scott-domain representable. The proof constructs an explicit continuous bounded-complete dcpo and proves the precise relative Scott topology. The exact Lean endpoint-retention audit passed; independent mathematical review remains pending. See Section 8 for the formal boundary.

Primary literature: Bennett–Lutzer, *Domain-representable spaces*, Fund. Math. 189 (2006), 255–268, [publisher](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/189/3/89203/domain-representable-spaces), establishes G-delta heredity for domain representability, not Scott-domain representability. Duke–Lutzer, *Scott Domain Representability of a Class of Generalized Ordered Spaces*, [author draft, 25 July 2007](https://www.math.wm.edu/~lutzer/drafts/ScottDuke.pdf), Theorem 3.2 gives Scott-domain representability when the underlying usual interval topology is locally compact, using compact intervals in a doubled carrier; Question 3.14 (draft p.9, image checked; the final journal PDF was not available in this search) asks specifically about the irrational Sorgenfrey line. Bennett–Lutzer, *Scott-representability of some spaces of Tall and Miskin*, [author draft](https://www.math.wm.edu/~lutzer/drafts/ScottAndMoore.pdf), shows that closed G-delta heredity fails in general. Thus none of these three is by itself an affirmative answer. The directed searches for the exact irrational Sorgenfrey question and Scott-domain models found these sources and related papers, not a matching later solution. Search is not exhaustive, no priority claim. The bitopological characterization of Kopperman–Kunzi–Waszkiewicz, Topology Appl. 139 (2004), 285–297, is not needed.

## 1. Transfer ledger

Origin: P29's countable boundary repair ([P29, sufficiency](../P29/README.md)) chooses physical cells whose closures lie in specified open sets before extracting maximal chains. Here the open sets are a decreasing Euclidean G-delta presentation G_n; the information objects are intervals of a split real carrier, not tree cylinders. The old tree result is not applied as a theorem about Scott domains. What transfers is the closed containment requirement and recovery of the point after a directed refinement.

Origin: P18's lexicographic split carrier ([P18](../P18/README.md)) and Duke–Lutzer's published doubled-interval construction. Here each real x has two adjacent copies x^- and x^+. Keeping the upper copy at an irrational lower endpoint lets the approximation remember the lower-limit topology instead of only the Euclidean topology. Merely deleting rational maximal points from the old domain is invalid: intersections can become rational singleton intervals.

New bridge: make the possible upper endpoints at any fixed precision level right-closed inside G_n and approximable from above, while every interval at level n fits in G_n with diameter below a shrinking budget. This couples the two independent mechanisms. It returns an actual member of the approximating domain for every centered family, even when the levels stay bounded. A separate approximation proof is needed for continuity of the order.

## 2. Endpoint sets with both closure and interpolation

Let A be a dense Euclidean G-delta in R, with A = intersection over n>=0 of nested open G_n. Each G_n is dense, and define d_n=1/(n+1).

For every n there exists a subset K_n of A with the following three properties.

(E1) If b is in G_n and for each e>0 there is c in K_n with b<=c<b+e, then b is in K_n.

(E2) Every b in K_n has other points of K_n arbitrarily close strictly on its right.

(E3) For every x in A there is b in K_n with x<b, b-x<d_n and [x,b] contained in G_n.

Construction. Each component J of G_n is an open real interval, possibly unbounded. Partition it by a locally finite, in J, increasing two-sided grid whose consecutive points have distance less than d_n/4 and accumulate at the two ends of J only. Such a grid is obtained by taking the image of the integers under an increasing homeomorphism R onto J and finitely subdividing each resulting bounded interval. In every nonempty open cell of this grid choose a nonempty compact perfect Cantor set contained in A and in the cell. To construct it, recursively select two disjoint closed intervals with nonempty interiors inside each preceding interval's interior and inside G_m at stage m, with lengths tending to zero. Density and openness allow these choices. The intersection of the nested finite unions is compact, perfect, and contained in A; its binary branches also show that every relatively open nonempty piece of it is uncountable.

Let F_n be the union of these Cantor sets over all cells and components. It is relatively closed in G_n because the cells are locally finite within each component, and F_n is contained in A. Define K_n to consist of the points b in F_n that are right accumulation points of F_n, namely every (b,b+e) meets F_n.

For E1, if one of the witnesses is b then b already belongs to K_n. Otherwise b is a limit from the right of points of F_n, so b belongs to F_n by its relative closedness and is a right accumulation point. For E2, every open interval on the right meeting F_n meets one of the compact perfect pieces in an uncountable set. Points of any real subset that are isolated from the right are at most countable: their right gaps can be assigned distinct rationals. Hence there is a point of K_n in that interval. For E3, use a whole open grid cell immediately to the right of the cell containing x (or the right cell at a grid point). Its endpoints lie less than d_n/2 from x, and it lies in the same component of G_n; it contains points of K_n by the same perfect-set argument. This proves all three properties, including arbitrarily near a deleted endpoint of G_n. The restriction to a locally finite grid is crucial only away from the boundary of G_n; allowing the grid to accumulate at the deleted boundary is deliberate.

## 3. The domain

Let L=R x {-,+} with the lexicographic order, where x^-<x^+ are adjacent. Write pi for real projection. Use the order topology on L as an auxiliary topology, not the topology on the domain.

Every nonempty bounded set in L has a supremum and infimum. For example, if the supremum of real coordinates is s and some element has real coordinate s, take the largest of the represented copies of s; otherwise take s^-. For the infimum reverse the rules (unattained real infimum gives s^+). Consequently each closed bounded order interval in L is compact by the standard compact-interval theorem for complete linear orders. This theorem does not require separability or metrizability. Equivalently its usual supremum proof starts with the set of points up to which a finite subcover exists, and uses the open cover at its supremum and any immediate successor to extend the covered initial segment.

Define D to consist of these nonempty closed order intervals, ordered by reverse inclusion:

* Positive-width intervals [a^i,b^+] (i=- or +), with a<b, for which some n satisfies b in K_n, [a,b] contained in G_n, and b-a<d_n. The left real endpoint a need not lie in A.
* The two zero-width intervals [x^-,x^+] and {x^+}, for every x in A.

Intervals are actual subsets of L, not tagged duplicates. In particular {x^-} is never allowed. Every interval contains an upper copy of a point of A.

## 4. Centered intersection lemma (the essential new endpoint retention)

**Lemma.** Every nonempty family E of members of D with the finite intersection property has intersection in D.

Proof. Fix any I0 in E. All intervals are closed in L; their traces on compact I0 have the FIP, hence the total intersection is nonempty. It is the order interval [l,b^+] with l the supremum of the lower endpoints and b the infimum of the real upper endpoints. The upper endpoint is b^+, even when the infimum is not attained: upper copies approaching b from above have infimum b^+ in the split order. Put a=pi(l). Then for every I in E its real interval contains [a,b]. Necessarily a<=b.

If E contains a zero-width interval, the intersection has upper endpoint x^+ for that irrational (more generally A-point) x, because all upper endpoints are upper copies and the intersection is nonempty. It is either the doubleton or the upper singleton, both in D.

Otherwise choose a witnessing level r(I) for each positive-width member (e.g. the least). There are two cases.

Unbounded levels. Given n some I has r(I)>=n. Its real interval lies in G_{r(I)} contained in G_n, so [a,b] lies in G_n. This is true for every n. Also 0<=b-a<d_{r(I)}, and these budgets approach zero along unbounded levels. Thus a=b belongs to A and the intersection is an allowed zero-width interval.

Bounded levels. The upper endpoints have real infimum b. There is a fixed level n among the finitely many levels such that for every e>0 some I of that level has real upper endpoint c in [b,b+e). Otherwise choose a positive forbidden gap for each level and take their finite minimum, contradicting the infimum. There is at least one member of this level; since its real interval contains [a,b], we have b in G_n, [a,b] contained in G_n, and b-a<d_n. Apply E1 to the arbitrarily close endpoints c in K_n. Thus b is in K_n and in A. If a<b, the intersection is an allowed positive-width interval at level n; if a=b, it is the allowed doubleton or upper singleton. No lower singleton can arise, because the upper endpoint is an upper copy.

This proves the lemma. Notice the distinction between unbounded levels and bounded levels; shrinking diameters alone would not control the latter. No compactness of the Sorgenfrey subspace has been assumed.

### Consequences

A nonempty directed family for the reverse-inclusion order has the FIP, so its supremum is its intersection by the lemma. Any nonempty bounded-above family has the FIP because an upper bound is a nonempty interval contained in every member, so its supremum also exists and is the intersection. Thus D is a dcpo and bounded-complete. In particular the intersection of any two compatible members is an actual member of D. If one's convention for Scott domain requires a least element, adjoin a fresh bottom; all the claims about maximal points below remain unchanged. The bottom is way below every element for nonempty directed tests, and joins involving bottom reduce to joins of the other members (or bottom alone).

## 5. Continuity of the order, not just bounded completeness

For q in D let V(q) consist of p in D such that q is contained in the order-topological interior of p in L.

First, p in V(q) implies p is way below q. If E is directed and q <= sup E in the reverse-inclusion order, its intersection is contained in q and therefore in int_L(p). Fix e0 in E. The subfamily contained in e0 is cofinal by directedness, so it has the same intersection. If no e of this cofinal family lies inside int_L(p), then the closed traces e minus int_L(p) in compact e0 have the FIP by directedness, giving a point of the intersection outside int_L(p), a contradiction. Hence some e lies in p, as required by the definition of way-below.

Second, V(q) is nonempty, directed, and has intersection q.

* For q=[a^i,b^+] of positive width choose one witnessing n. By E2 choose upper endpoints b' in K_n strictly above b and arbitrarily close to b. The compact real interval [a,b] lies inside open G_n, so small enlargements of both real ends remain in G_n; the strict width inequality permits the same small enlargements. If i=+, keep the left endpoint a^+, which is an interior point of any positive-width interval starting there (its immediate predecessor is a^-). If i=-, move the left real endpoint slightly to the left, tending to a from below, so that a^- lies in the interior. The resulting positive-width intervals lie in D at level n, contain q in their interiors, and their intersection is q, using the split-order endpoint rules. All endpoint perturbations can be chosen independently within one fixed positive real margin.
* For q={x^+}, choose b_n by E3 and use [x^+,b_n^+]. These have q in their interiors and intersection {x^+}, since b_n-x<d_n.
* For q=[x^-,x^+], choose b_n by E3 and move the left real endpoint to a_n<x sufficiently close to x that [a_n,b_n] remains inside G_n, b_n-a_n<d_n, and x-a_n<d_n. Use [a_n^-,b_n^+]. Both copies of x are in its interior; their intersection over n is the doubleton, because both endpoints tend to x from outside.

In all cases any two members of V(q) have a nonempty intersection in D by the lemma, and its interior contains q (interior commutes with finite intersections). Thus V(q) is directed. Its intersection is exactly q by the exhibited approximants, hence its supremum is q.

Finally, every way-below element w of q is below some member p of V(q) by the definition of way-below applied to this directed family. The way-below set is therefore directed and has supremum q: for two of its elements choose dominating members of V(q) and then a common upper bound in V(q); all its members lie below q, and V(q) is a subset. This proves that D is a continuous poset. Together with the preceding section it is a Scott domain.

## 6. Maximal elements and exact topology

Every positive-width interval has an upper singleton {b^+} in D contained in it, since b is in K_n subset A. Every allowed doubleton has its upper singleton in D. An upper singleton cannot be strictly refined by any nonempty member. Thus the maximal elements are exactly m_x={x^+}, x in A, and x -> m_x is a bijection. A newly adjoined bottom is not maximal.

Prove equality of topologies in both directions without assuming an unproved formula for the entire way-below relation.

For any p in D let O_p={q in D:q subset int_L(p)}. This is upward closed for reverse inclusion, and is inaccessible by directed suprema by the same compact-intersection argument used in Section 5. Thus it is Scott-open.

Given x in A and e>0 choose a level n with d_n<e and b by E3. The interval p=[x^+,b^+] lies in D. Its left endpoint x^+ is interior in L, since x^- is its immediate predecessor. Hence m_x belongs to O_p. The maximal-point trace is contained in {m_y : x<=y<=b, y in A}, which lies in the desired lower-limit neighborhood [x,x+e) intersect A. This proves that each lower-limit neighborhood contains a relative Scott neighborhood.

Conversely suppose a Scott-open O contains m_x. Consider all positive-width intervals of D with left endpoint exactly x^+. They form a nonempty directed family (two intersect in a member with the same left endpoint and positive width), and by E3 their intersection is m_x. Scott inaccessibility gives one interval [x^+,b^+] in O. Upward closure puts m_y in O whenever y in A and x<=y<=b. In particular [x,b) intersect A is a lower-limit neighborhood of x inside the trace of O. Thus every relative Scott-open set pulls back to a lower-limit open set.

This completes the homeomorphism and proves the written affirmative answer to P23, taking A=R minus Q, with G_n=R minus the first n+1 enumerated rationals. Empty A is not relevant; the generalization assumes density and G-delta. The proof does not assert Scott-domain representability of every G-delta subspace of every Scott domain, or even of all GO refinements of a dense G-delta real set.

## 7. Rejection tests and scope of formalization

A naive unranked interval family fails: choose irrational lower and upper endpoints converging to a rational from below and above, respectively. The centered intersection is a rational doubleton or singleton; the desired maximal space does not contain it. Ranking only the diameters while allowing arbitrary upper endpoints at a single level also fails, because an intersection can shrink to a rational at that fixed level. Choosing isolated grid endpoints with no right interpolation fixes some intersections but not the continuity proof: for a positive-width interval ending at a grid point, larger intervals at that level may not approximate its upper endpoint from above. The right-accumulation subset of the Cantor carriers repairs both requirements simultaneously. A finite experiment can test endpoint and tag bookkeeping, but cannot certify the infinite Cantor, order continuity, or Scott-topology arguments.

The formal companion certifies the endpoint-retention and precision-level bridge over real coordinates (not merely a finite abstraction). The split-line compactness, Cantor-grid existence, and exact reconstruction remain written. No independent review or claim of priority is made.

## 8. Exact formal audit and boundary

[Lean source](P23RankedSplit.lean), byte-identical to the source at [research commit 4602b11](https://github.com/luiscnoguera/Topology-Open-Problems/commit/4602b114d5f021d6b2c3e72e8e104d123b14340b), blob `b0f91577aa43fe37ecadd36c55ca1557242f32b4`. [Dedicated run 48940947955](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48940947955), job 150525515307: SUCCESS. The checked-out SHA was explicitly tested against GITHUB_SHA. The log was read again and each of `near_some_level`, `retained_rank`, `unbounded_rank`, `reciprocal_budget`, `ranked_intersection` was reported with exactly the standard axioms propext, Classical.choice, Quot.sound. No sorryAx or added axiom. These theorems prove the real-coordinate intersection argument with explicit hypotheses (endpoint right-closure, containment, upper endpoint approximation and budgets); the construction and verification of those hypotheses, compact split carrier, continuous order and maximal-point homeomorphism are proved in Sections 2–6 in ordinary mathematics, not claimed as an end-to-end Lean proof. No finite experiment is counted as evidence. No claim of novelty or independent peer review.
