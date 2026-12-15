# m1523 — A separable Suslinian continuum need not be hereditarily separable

**Visual proof**

- [m1523: Separable Suslinian continua and the Suslin hypothesis](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6fefa5dc7617a21e14623461e824f54c3a20d456/media/proof-series/m1523-visual-proof.mp4)


Luis Noguera research program. Chapter 65, Problem 5.5, draft p.700, [PDF p.710](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=710). The literal question does not assume local connectedness.

**Answer: independent relative to consistency of ZFC.** More precisely the assertion is equivalent to the Suslin Hypothesis (SH), using the following published inputs.

## Counterexample direction: countable frontier recovery

Assume a Souslin line exists, taken in the compact connected ordered form S, with the countable chain condition but not separable. By Daniel–Nikiel–Treybig–Tuncali–Tymchatyn, *On Suslinian Continua*, Canad. Math. Bull. 48 (2005), 195–202, Example 3, there is a Hausdorff compactification Z of the half-line A=[0,infinity) whose remainder R is homeomorphic to S. The example cites their *On perfectly normal compacta*, Theorem 4.4. Z is connected and separable as the closure of the connected separable half-line. It is not hereditarily separable since R is not separable.

Here is an explicit verification of the Suslinian property by countable frontier charging. The half-line A is open in Z because it is locally compact and Z is Hausdorff. Its nonnegative rational points D form a countable subset of Z. For x in A and y in Z distinct from x, choose a relatively open bounded interval U in A containing x whose closure in A avoids y if y belongs to A. Choose rational endpoints (use [0,b) at 0). The closure of U in Z agrees with its compact closure in A, so y is outside that closure also when y belongs to R. Its frontier is a finite subset of D. Consequently any connected set C containing x and y must meet D: otherwise U and Z minus closure U give a separation of C. This establishes that every nondegenerate subcontinuum not contained in R meets D.

Take any family of pairwise disjoint nondegenerate subcontinua of Z. The members not contained in R inject into D by choosing a witness in their intersection with D. The other members are nondegenerate subcontinua of R, hence closed ordered intervals of S with nonempty interior. Their interiors are pairwise disjoint, and the countable chain condition on S implies this second subfamily is also countable. Thus the entire family is countable. This proves Z is Suslinian and gives the required counterexample when SH fails.

## Affirmative direction

Under SH every Suslinian continuum is metrizable by Banakh–Fedorchuk–Nikiel–Tuncali, *The Suslinian number and other cardinal invariants of continua*, Fund. Math. 209 (2010), 43–57, Corollary 4 of [arXiv:0903.0813](https://arxiv.org/abs/0903.0813). Every compact metrizable space is second countable and hence hereditarily separable. The two directions prove the asserted equivalence to SH. Since SH and its negation are relatively consistent with ZFC, the literal question is independent.

## Attribution and scope

The compactification itself and its Suslinian property were explicitly reported in Example 3 of the 2005 paper; Daniel–Tuncali, *Hereditary separability in Hausdorff continua*, Appl. Gen. Topol. 13 (2012), 51–60, p.52, explicitly point out that this witness makes local connectedness essential in the corresponding question. Therefore the result is known. The project writes out the countable frontier proof of the disjoint-family property, not a claim to a new compactification or historical priority. The full proof of the cited compactification theorem was not inspected; do not assert this argument is historically different from it. The locally connected version is not answered here. 

Primary sources:
- https://doi.org/10.4153/CMB-2005-017-4 (Example 3, p.196).
- https://riunet.upv.es/server/api/core/bitstreams/d57643ff-9910-40df-ae9a-5959fde6d183/content (p.52).
- https://arxiv.org/abs/0903.0813 (Corollary 4).

Lean: M1523Ray.lean checks the frontier intersection, the countable-witness lemma and the countability of the disjoint family given the separating neighborhoods and remainder property. The compactification, SH consistency and metrizability theorem are external inputs; the interval neighborhoods and separability arguments are justified in writing. No formalization of set-theoretic independence is claimed. [Successful strict audit 49201285687](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49201285687), source commit `acee4bc333da99e42ebf7caa0579dbd450c5232a`: all four declarations `hits_frontier`, `ray_hit`, `countable_off`, `countable_family` use only `propext`, `Classical.choice`, `Quot.sound`. The earlier audit failed on a non-subset witness and a countability API name; both repaired. [Lean source](M1523Ray.lean).

