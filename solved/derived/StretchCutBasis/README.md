# P1010 — weighted cut transfer with stretch

The verified weighted cut basis now permits a multiplicative distortion K>=0 in its budget: sum_i l_i |b_i(a)-b_i(b)| <= K d_A(a,b), instead of requiring K=1. All other hypotheses (nonnegative coordinates vanishing at a common root, oriented edge length bounds, and exact scalar reconstruction) are unchanged.

For a cone-linear pseudometric extension T of bound C, extend each cut by T and evaluate against the root. The same scalar reconstruction formula as in CutBasis yields a linear extension of norm at most CK. The key is that the sum of the weighted extended cuts is T applied to their sum, which is a pseudometric of Lipschitz bound K. Thus lambda <= K Lambda under this certificate.

## Finite-domain corollary (written mathematical proof, tree instantiation not separately verified in Lean)

Suppose A has n>=2 points. Choose a minimum-weight spanning tree of the complete graph on A with edge weights d_A. Root it at a point a0. For each edge oriented away from the root, use the indicator b_i of the component below the edge and weight l_i equal to the edge length. The scalar reconstruction is the telescoping sum along the path from the root to a vertex. The cut budget for a,b equals the sum of edge lengths along the unique tree path from a to b. Each of those edges has weight at most d_A(a,b): otherwise replacing it by the edge ab would yield a spanning tree of smaller total weight. There are at most n-1 edges on the path. Consequently K=n-1 is valid, and lambda(A,X) <= (n-1) Lambda(A,X). This bound is independent of diameter/minimum-separation ratio. Finite domains have all pseudometrics Lipschitz, so the whole-cone operator assumption is appropriate. The inequality is meaningful when Lambda is finite; if no bounded extension exists, the extended-real upper bound is vacuous.

This is a conditional theorem formally checked in Lean, plus a finite-dimensional corollary established by the written spanning-tree argument. No novelty or universal constant independent of n is claimed. Potential next step: replace a single tree by a weighted family of hierarchies with smaller expected stretch, keeping their scalar reconstruction identities.

[Lean source](StretchCutBasis.lean) · [CI 48402238124](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48402238124) at 6be6d9372c5851522b3c37d5cd1b36cd8c36c805. Three audited theorems (weighted_budget, E_bound, cut_basis_comparison), only propext, Classical.choice, Quot.sound; no sorryAx.
