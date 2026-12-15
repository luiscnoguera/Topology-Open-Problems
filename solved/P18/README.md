# P18 — compact lexicographic triple counterexample

**Visual proof**

- [m17 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6a28088c13ee06ebeb35b310827c30dab63fd5a2/media/proof-series/m17-visual-proof.mp4)

Source: Bennett and Lutzer, Selected ordered space problems, chapter 1, p. 5, Question 11(a), printed marginal number 18, [publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf). The question asks whether a GO-space with a dense Lindelöf subspace off its diagonal must be separable.

## Counterexample

Let L be the lexicographic product of the extended real line [-infinity,+infinity] and {0,1,2}, with the order topology. It is a compact LOTS: the lexicographic order has endpoints, and every nonempty subset S has a supremum. Take the supremum a of the first coordinates of S. If some elements of S lie over a, use the largest index of such an element; otherwise use (a,0). This is the least upper bound directly from the lexicographic inequalities. Thus the order is complete and compact in its interval topology.

Every point (r,1), r real, is isolated since its open interval between (r,0) and (r,2) is a singleton. Hence a dense subset must contain uncountably many isolated points and L is not separable.

Write pi for the first-coordinate projection. Let D0 consist of all pairs of points of L with distinct first coordinates. For rationals r<s, let K(r,s) be the union of the rectangles
(-infinity,(r,2)] × [(s,0),+infinity)
and its coordinate swap, where rays are in L (and include the order endpoints). Each rectangle is compact, and the countable union of K(r,s) is exactly D0, by density of rationals in the extended real order. Thus D0 is sigma-compact and Lindelöf.

To D0 add all distinct pairs over the same endpoint (-infinity or +infinity), finitely many. Call the resulting subspace D. It is Lindelöf and contains no diagonal points. It is dense off the diagonal: pairs with distinct projections or over a common endpoint already lie in D. For a distinct pair over the same finite real r, at least one index is 0 or 2. In every neighborhood of (r,0) there are points over reals strictly below r; in every neighborhood of (r,2) there are points over reals strictly above r. This follows from the open interval basis and the density of the real order. Holding the other point of the pair fixed, every product neighborhood therefore meets D0. Thus D is dense in L² minus the diagonal.

The construction gives a negative answer in ZFC, even among compact LOTS. It demonstrates why the isolated-point obstruction found in P19 cannot just be removed from its hypotheses. The written proof uses no additional set-theoretic axiom such as CH. The literature search also found earlier conditional Michael-type examples with Lindelöf finite powers, but they are not needed by this construction.

## Formal verification

[Lean source](LexTriple.lean) · [CI 48415253712](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48415253712), commit 8bf39b22291c97bb561fe1bcc20dc3e6d3ac8f5d. Six audited theorems including P18_candidate, all depending only on propext, Classical.choice and Quot.sound, without sorryAx. The order topology makes L a LOTS and therefore a GO-space. The ambient closure statement with D contained off the diagonal implies relative density by the subspace closure formula. Independent review remain unverified.


## Alternative proof through the common core

[Common ordered witness theorem](../derived/UnifiedOrderedWitnesses/README.md) reconstructs this answer using the same invariant as the other ordered-space problem. [Verified CI 48434394972](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48434394972).
