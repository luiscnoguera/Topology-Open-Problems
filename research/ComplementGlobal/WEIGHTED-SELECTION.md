# Weighted selection of a principal complement (m1501, partial)

Luis Noguera, 2026-12-14. Chapter 64 Q6 asks whether every complemented quasi-uniformity admits a principal complement. This theorem removes the vertex-isolation hypothesis from the earlier matching theorem when the functional test family has a countable sup-dense subset. It does not settle the unrestricted question. Published input: de Jager–Künzi, 2006, Proposition 4 (a complement may be replaced by one with countable base), and the standard quasi-pseudometric generation theorem (Fletcher–Lindgren). No historical priority claim.

## 1. Exact functional meet test

For U a quasi-uniformity on X let F(U) be the bounded functions f:X->[0,1] with the property that for every epsilon>0 there is R in U such that f(y)-f(x)<epsilon whenever (x,y) in R. As proved in research/RamseyComplement/MATCHING-COMPLEMENTS.md, U meet V is indiscrete iff F(U) intersect F(V) contains no nonconstant function. The forward direction uses the quasi-uniformity of the relations f(y)-f(x)<epsilon; the converse uses a separating quasi-pseudometric d coarser than the nonindiscrete meet and the bounded function min(1,d(x,-)).

## 2. The theorem

Suppose U has a complement V and F(U) is separable for the sup metric. Then U has a principal complement. No restriction on |X| and no vertex-isolation hypothesis is needed.

Choose R0 in U and S0 in V with R0 intersect S0=Delta. There is a quasi-pseudometric e on X whose induced quasi-uniformity is coarser than V and some delta>0 with {(x,y):e(x,y)<delta} subset S0, by the standard quasi-pseudometric generation theorem. In fact such a countably based coarsening of V still complements U, as also follows from the published Proposition 4; we need only the small-ball property.

Take a countable sup-dense family G in F(U). List all pairs (g,r) with g in G and r a positive rational such that for every S in V there is (x,y) in S with g(y)-g(x)>r. The list is finite or countably infinite. For its j-th task, j>=1, choose a witness edge (x_j,y_j) satisfying that inequality and
  e(x_j,y_j)<delta/2^(j+1).
This is possible because the displayed e-ball belongs to V, and no additional disjointness constraint is imposed.

Let E be the set of chosen directed edges and P the reflexive transitive closure of E. Any off-diagonal pair in P has a finite directed path with no repeated vertices: erase directed cycles whenever a vertex repeats, preserving endpoints. Consequently every edge on the remaining path is distinct. Assign to each distinct edge one of its task indices, with no index reused. By the triangle inequality,
  e(x,y) <= sum of e-costs of those edges
         < delta * sum_{j>=1} 2^(-j-1) <= delta/2 < delta.
The diagonal has e-cost zero. Hence P subset S0 and R0 intersect P=Delta. Thus U join fil(P) is discrete. This works even when the chosen edges share arbitrary vertices or form directed cycles.

To prove the meet is indiscrete, take any nonconstant f in F(U). Since V is a complement, f is not in F(V). There is epsilon>0 such that every S in V contains (x,y) with f(y)-f(x)>=epsilon. Pick g in G with sup error <epsilon/8, and a rational r strictly between epsilon/2 and 3epsilon/4. Then every S in V contains a pair with g(y)-g(x)>3epsilon/4>r, so (g,r) is a listed task. At its chosen edge, f(y_j)-f(x_j)>r-epsilon/4>0. Thus f cannot be nonincreasing along P, which is exactly membership in F(fil(P)). The functional meet test proves U meet fil(P)=I.

This also handles a finite or empty task list: if no nonconstant function exists, U is indiscrete by the generation theorem and the empty edge set generates its discrete complement.

## 3. A concrete scope

The separability hypothesis holds, for example, when U's symmetrization is a totally bounded pseudometrizable uniformity. Every f in F(U) is uniformly continuous for the symmetrized uniformity, because a symmetric entourage controls both f(y)-f(x) and its negative. After identifying zero-distance points, these functions extend continuously to its compact metric completion. The space of continuous real-valued functions on a compact metric space is sup-separable, and every subspace is separable. Hence every complemented quasi-uniformity with such a symmetrization has a principal complement, even on uncountable X.

It does NOT follow merely from X being countable or U being countably based: the function space for a countable discrete space is already nonseparable in the sup metric.

## 4. Why the simpler metric-envelope argument was insufficient

For quasi-pseudometrics d,e generating complementary quasi-uniformities, the shortest-path envelope of min(d,e) is identically zero (otherwise its induced quasi-uniformity is a nonindiscrete common lower bound). But the converse need not follow: the meet can detect other moduli of uniform continuity than the original d,e. Small sum of d-costs along paths with unbounded numbers of edges need not imply small sum of sqrt(d)-costs. Therefore selecting countably many paths just for the original d,e does not establish the meet condition for every common lower bound. We do not claim a theorem for arbitrary countably based complementary pairs or for merely separable metric spaces. The countable sup-dense functional family in Section 2 fixes exactly this gap.

A general solution still requires handling the potentially nonseparable functional family, or another argument replacing it. The weighted simple-path bound is audited abstractly in GlobalCore.lean; the functional generation and infinite selection arguments are written proofs.
