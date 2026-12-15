# P19 — no dense Lindelöf off-diagonal subspace of a Souslin space

**Visual proof**

- [m18 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6a28088c13ee06ebeb35b310827c30dab63fd5a2/media/proof-series/m18-visual-proof.mp4)

Source: Bennett and Lutzer, Selected ordered space problems, chapter 1, p. 5, Question 11(b), printed marginal problem 19. [Publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf); [authors' draft](https://www.math.wm.edu/~lutzer/drafts/OPITIIpaper.pdf). A Souslin space in this ordered-space setting is a nonseparable LOTS with countable cellularity (see [Bennett–Lutzer, Point-countable bases](https://www.math.wm.edu/~lutzer/papers/PointCtblBases.pdf), discussion of Theorem 5.3).

**Answer: negative.** More generally, for a GO-space X with countably many isolated points, a dense Lindelöf subspace D of X² minus the diagonal implies separability. Countable cellularity guarantees the isolated-point hypothesis. This also establishes a restricted positive answer to P18, not its general answer.

## Proof

Let (a,b) be a pair with a<=b and no point strictly between a and b; allow a=b. Define R(a,b)=((-infty,b) × (a,infty)) union ((a,infty) × (-infty,b)). These are open off-diagonal subsets: a point belonging to both rays would lie strictly between a and b. They cover every distinct ordered pair x<y: if a point z lies strictly between x and y use a=b=z; otherwise use a=x,b=y. The swapped rectangle covers the reverse order.

Use the Lindelöf property of D to select a countable subfamily covering D. Let E be the set of first endpoints a of these cuts. If V is a convex open subset containing distinct x,y, density of D supplies (u,v) in D intersect V² (it is enough that (x,y) is in the ambient closure of D). The pair belongs to one selected R(a,b). After swapping coordinates if needed, u<b and a<v. The absence of any point strictly between a,b implies u<=a, and a<=v, so convexity gives a in V. Thus E meets every nonsingleton open convex set. In a GO-space every open set has a convex open neighborhood of any of its points; when that neighborhood is a singleton the point is isolated. Therefore E union Iso(X) is dense.

If X has CCC, the open singletons form a pairwise disjoint family of nonempty open sets and there are countably many. Thus X is separable. This contradicts the definition of a Souslin space. The argument applies to any GO-space satisfying CCC, regardless of whether Souslin lines exist in the ambient model of ZFC.

## Formal verification and scope

[OrderedCuts.lean](OrderedCuts.lean) · [CI 48414336678](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48414336678), source commit 364f30d281e15eb3dca98828fd7c7079cf31bd08. Four printed audits: countable_interval_witnesses, dense_offdiag_countable_plus_isolated, p18_countable_isolated, p19_no_dense_lindelof_of_CCC_nonseparable. Only propext, Classical.choice, Quot.sound; no sorryAx. Explicit open-ray and convex-open-basis hypotheses hold by the definition of GO-space. Relative density of a subspace of the off-diagonal implies the ambient-closure formulation in the theorem by the subspace closure formula. CCC is expressed as countability of disjoint nonempty open families indexed by a subset of X, which follows from ordinary CCC; independent review unverified. The general P18 question is being investigated separately.

This proof transfers cut certificates and countable witness selection (P1010/P1011) to the beginning of the book; no metric or group structure is required.


## Alternative proof through the common core

[Common ordered witness theorem](../derived/UnifiedOrderedWitnesses/README.md) reconstructs this answer using the same invariant as the other ordered-space problem. [Verified CI 48434394972](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48434394972).
