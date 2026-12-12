# P83 — a ZFC counterexample by columns with compact support bounds

The target is Liu and Tanaka, [pp. 23–24, Problem 2, margin 83](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=37). We construct a regular T1 Fréchet space with a point-countable k-network and **no subspace** homeomorphic to the uncountable sequential fan. Even at its sole nonisolated point there is no countable local cs* family. This is a written proof. No priority claim is intended.

## Parameter and topology

Take an uncountable subspace A of [0,1] all of whose compact subsets are countable. For completeness, enumerate all nonempty perfect subsets of the interval in continuum many steps. There are at most continuum many by second countability and each has size continuum by nested disjoint binary splitting into successively smaller relatively open sets with disjoint closures. At each step mark two fresh points, one in and one out, and let A consist of the in-points. Fewer than continuum many choices precede any step. An uncountable compact subset of A would be closed in the interval and contain a nonempty perfect set. Indeed remove all basic opens meeting that compactum countably, leaving a nonempty closed set with no isolated points. This contradicts the out-marks.

Put D = A × ℕ, write π for projection onto A and let X = D ∪ {p} with p new. Isolate D. The open neighborhoods of p are exactly X minus E where

1. πE is contained in a compact subset C of A, and
2. each column of E is finite.

These exceptional sets form an ideal containing finite sets. All these neighborhoods and isolated singletons are clopen, giving regularity and T1.

Use the following metric observation throughout. If B ⊆ A is contained in no compact subset of A, its closure in [0,1] contains some t outside A. Distinct points of B tending to t form an infinite closed discrete subset of A. Conversely a closed discrete subset of A meets every compact subset of A in finitely many points.

## Fréchet property and the compact test

If p belongs to the closure of H ⊆ D, then either H has an infinite column or πH escapes every compact bound. In the former case enumerate distinct points in that column. In the latter lift one point of H over each member of the closed discrete sequence above. Either sequence eventually misses every exceptional set, hence converges to p. All other closure tests are trivial.

For S ⊆ D, {p} ∪ S is compact exactly when πS is closed discrete in A. Indeed compactness is equivalent to S meeting each exceptional set finitely, by the open cover consisting of one neighborhood of p and remaining singletons. A closed discrete projection suffices by the two ideal conditions. In the other direction, failure of closed discreteness gives distinct projected points converging to a point of A. One lift per point is an infinite exceptional subset of S, using the convergent sequence with its limit as compact bound. Compact sets missing p are finite.

Fix a countable base of A and let V range over its finite unions, including the empty one. Use the following single k-network:

- all singletons in X,
- all column tails {a} × [m,∞) for natural m,
- all (A ∖ V) × ℕ.

Only the tails of its own column can contain a given isolated point among the second group. The third group is countable. Given compact {p} ∪ S inside X minus E, put B = πS and choose C as above. The closed discrete B meets C in a finite set F. Since B ∖ F is closed in A, finitely many basic opens cover C with union V avoiding B ∖ F. The third-group label misses E and covers S off F. For each a in F choose a tail above all exceptions there, then cover the finitely many remaining terms of S there by their own singletons. Add {p}. Every selected set lies in the requested open set. This also explains why countably many coarse labels can suffice for neighborhood coverage while the uncountably many separate tails remain useful.

## No uncountable fan

Even for arbitrary uncountably many pairwise disjoint nonempty subsets of D, select one point per subset. Their projections form an uncountable set since columns are countable. No compact subset of A contains this set. Pass to an infinite closed discrete sequence of distinct projections by the observation above, retaining the selected lifts. These lifts converge to p and come from different subsets. In a putative fan the apex must be p. Apply the argument to its arms without the apex. The resulting transversal cannot converge in the fan since deleting at most one point per arm leaves an apex neighborhood in the quotient topology. Convergence in X would imply convergence in the subspace. This excludes mixed arms as well as vertical ones.

## Failure of synchronization

For **every** countable family N of subsets containing p we exhibit one open U at p and one sequence in U converging to p for which **no** member of N contained in U catches even one term.

For each label take the projection of its trace on D. The isolated points of each projection are countable by second countability. Choose a in A outside the union of those countably many countable sets. Index the labels meeting column a by distinct positive integers i. In each such label pick a point of D whose projection differs from a, is within 1/i of a and avoids all earlier choices of projections. This is possible because a is nonisolated in that projection. The chosen points form an exceptional set E, with at most one point per column and projections bounded by their union with {a}, compact in A. This includes the finite and empty cases. Now U = X ∖ E contains the whole column a. Its vertical enumeration converges to p, yet every candidate meeting the column was hit by E. Restricting a point-countable cs* network to its members through p gives the impossible family.

## Checks on the construction

- If A itself were uncountable compact, the columns would give the forbidden fan. Compact bounds must be taken inside A.
- If A were countable, adding p to every tail and coarse label would work. The diagonal uses uncountability.
- In the actual example, for any U as above, the coarse label outside V with V covering C alone may miss too much. Instead cover A ∖ C by countably many complements of finite basic unions covering C (separate each outside point from C). Add the countably many tails and needed singletons on C and {p}. This covers U exactly, in agreement with the earlier local reduction.
- The construction fails the quotient s-image premise of P82 by Tanaka's characterization recalled on p. 24. It gives no negative conclusion for P82.
