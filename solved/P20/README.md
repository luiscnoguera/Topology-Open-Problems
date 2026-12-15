# P20 — affirmative ZFC answer by Bernstein integer fibers

**Visual proof**

- [m19 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/56cdb5471b65d49c844885f74138968b841286fa/media/proof-series/m19-visual-proof.mp4)

Status: complete project reconstruction using published ingredients; integrated Lean theorem verified. Original question: Bennett–Lutzer, chapter 1 Q12, printed number 20 in *Open Problems in Topology II* (2007). [Author draft Q12](https://www.math.wm.edu/~lutzer/drafts/OPITIIpaper.pdf) has different marginal numbering. The question asks for a nonmetrizable Lindelöf LOTS with a countable open rectangular cover of the off-diagonal.

## Proof

Let B be an uncountable subset of R containing no uncountable closed subset of R. Existence in ZFC: every uncountable closed subset has size continuum by the perfect-set theorem, and the family of these sets has size at most continuum by the countable basis. Enumerate that family surjectively by the initial ordinal of cardinal continuum. At each stage choose two new distinct points from the enumerated closed set, avoiding both coordinates of earlier choices. The set of used points has size less than continuum, since the index is smaller than the initial ordinal; this uses no regularity assumption on the continuum. The first choices are injectively indexed by the continuum, hence form an uncountable set B. Every second choice is outside B. Thus each uncountable closed set meets the complement of B.

Let X = ((R minus B) × {0}) union (B × Z) with its lexicographic order topology. The first-coordinate projection pi has countable fibers; points over B are isolated because they have immediate integer neighbors. At a point (a,0) over the complement of B, every open neighborhood contains pi^{-1}(V) for some real open interval V containing a. Indeed, the endpoints of a smaller order interval must have strictly smaller and larger real coordinates, respectively. For any open cover, choose such a neighborhood and interval for each a outside B. By second countability of R, a countable subfamily of the intervals has the same union V. The residual closed set R minus V is contained in B, hence countable. Its inverse image is countable, so adding one cover member for each remaining point gives a countable subcover. X is Lindelöf.

Uncountably many isolated points force nonseparability. Since metrizable Lindelöf spaces are separable, X is not metrizable.

For each rational r take the rectangle pi^{-1}((-infinity,r)) × pi^{-1}((r,infinity)) and its transpose. These are open because the inverse images of real open rays are open. They separate distinct real coordinates. For each pair of distinct integers i,j, also take G_i × G_j, where G_i={(a,i):a in B}. These are disjoint open levels, and separate distinct points in the same fiber. The union of all these countably many rectangles is exactly the complement of the diagonal.

## Provenance

Bennett–Lutzer, *Off-diagonal metrization theorems* (1997), [paper](https://www.math.wm.edu/~lutzer/papers/OffDiagonal.pdf), gives the rectangular-cover mechanism and conditional examples. Bennett–Lutzer, *Recent developments in the topology of ordered spaces* (2002), [survey, Example 5.16(b)](https://www.math.wm.edu/~lutzer/drafts/PragueSurveyFinal.pdf), supplies the Bernstein lexicographic construction. The project combines these ingredients and formalizes the full statement. or independent mathematical review is claimed.

## Verification

[Combined Lean source](P20.lean) · [CI 48438080252](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438080252) · exact commit ceeb49f3da9efe9f946bf8cb353045fcf79b6757 · blob 68a6cbb9b24c128d34c2156890f43f9bfe08d62c. Nine printed audits, including BernsteinFibers.P20_ZFC, with only propext, Classical.choice and Quot.sound. The statement explicitly gives a sequence of open disjoint rectangle factors and equality of its union with the off-diagonal. No sorryAx, no CH, no diamond. [Independent Bernstein existence audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48437792695); [fiber realization audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48436864529). Lean 4.19/mathlib 4.19.

## Connections

[P18/P19 common ordered witness core](../derived/UnifiedOrderedWitnesses/README.md), [P20 CCC exclusion](../derived/ConvexSeparation/README.md), [P1011 fiber techniques](../derived/InverseFiber/README.md), [ranked inference](../derived/RankedRules/README.md). Countable observations on a base, discrete fiber labels, and a small closed residual combine with ordinal fresh-witness selection. The verified CCC obstruction explains why the example necessarily has large cellularity.
