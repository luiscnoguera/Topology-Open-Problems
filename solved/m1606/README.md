# m1606 · A norm matrix criterion for coarse ball bases

**Visual proof**

- [m1606 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6a28088c13ee06ebeb35b310827c30dab63fd5a2/media/proof-series/m1606-visual-proof.mp4)

Luis Noguera · [Chapter 69, F. G. Lupiáñez, Problem 13, p. 735](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=745).

Give an intrinsic description of the infinite-dimensional Banach spaces in which the basis of all open balls is coarse, meaning that it contains no locally finite cover.

## Criterion

Take **any** dense set D of cardinality κ equal to the density of the space. Only the table d(p,q) = ‖p−q‖ on D is used below. In particular one can use the rational span of a dense family. No dual, ambient embedding, choice of centers in the completion or restriction on radii is required.

Consider nonempty real matrices with rows D and at most κ columns. For each column f require a finite infimum b < 0 and the following numerical tests on every pair of rows:

    |f(p) − f(q)| ≤ d(p,q) ≤ f(p) + f(q) − 2b.

Form two trees of finite strings, numbering positions from 1. In both, consecutive rows satisfy d(p_n,p_{n+1}) ≤ 2^(−n). Include the empty string.

* In the first tree choose rows p_n with **every** entry at row p_n at least −2^(−n).
* In the second choose pairs (p_n,i_n) with all column indices distinct and entry i_n at row p_n less than 2^(−n).

**The basis is coarse iff every such matrix has an infinite branch in at least one tree.** Equivalently, noncoarseness has a certificate consisting of a matrix and decreasing ordinal labels below κ⁺ on the two trees (strict decrease on each extension). For a separable space this needs just a countable array and two countable ordinal rankings. In a countable table the pair tests, infimum tests and membership of any finite string are Borel conditions on the entries. Thus the certificate search uses a well-foundedness test on countable trees even when the original space has uncountably many points. This is a structural criterion, not a claim of an effective decision algorithm.

## Proof

For a column choose rows q_n with f(q_n) tending to b. The upper bound on d makes these rows Cauchy. By completeness they converge to a point a. Let q tend to a along these rows in both inequalities to get d(p,a) = f(p) − b. Thus each column recovers exactly one signed distance d(·,a) − r with r = −b > 0. Conversely every such profile satisfies the two inequalities and has the required infimum by density. This step prevents arbitrary Lipschitz functions from coding other shapes.

Use the recovered open balls. Along a branch the row sequence converges by the summable step bounds. In the first tree the limit lies in no ball, by continuity applied separately to each column. Conversely if x is uncovered take rows within 2^(−n−3) of x. They obey the step bounds and the first test.

In the second tree the limit x has infinitely many distinct indexed balls meeting every neighborhood. Indeed the distance to each selected ball is the positive part of its signed distance (by moving along the line to the center), bounded at x by d(x,p_n) + 2^(−n). Conversely if local finiteness fails at x, pick a fresh ball meeting the neighborhood of radius 2^(−n−3) at every step. Using rows as above gives the second test by the triangle inequality. Hence absence of both branches recovers a locally finite cover. Removing duplicate balls preserves this conclusion.

Finally any locally finite cover by open balls has size at most κ. Assign a row inside each ball. Only finitely many balls can be assigned to a given row. Its columns therefore fit the matrix bound, and both trees are well founded. Ranking by the supremum of child ranks plus one gives ranks below κ⁺ since each tree has at most κ nodes and κ⁺ is regular. Conversely ordinals cannot decrease infinitely. This proves both directions and independence of the chosen dense presentation.

## Scope and checks

The proof combines dense traces with two separate failure witnesses. Testing coverage only on D would miss a point of the completion. Testing only point-finiteness would miss balls approaching a point from outside. For example on the line the intervals (1/(n+1),1/n) are point-finite but give a branch of the second kind at zero. The chapter credits Corson for the reflexive obstruction and contrasts c₀. Neither result is used as a premise. This criterion concerns the given norm and arbitrary positive radii. No priority claim. [Lean](Gap.lean) checks only two metric margin estimates.

[Lean audit and exact scope](../../research/Madrid-audit.md)
