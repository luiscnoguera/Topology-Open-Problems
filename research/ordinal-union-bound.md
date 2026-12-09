# Quantitative finite union bound — verified extraction

2026-12-09. The Lean module [OrdinalUnion.lean](../OrdinalUnion.lean) passed [CI run 48367531491](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48367531491) at commit 9759a326c43f8a4fb7c9b19c6003d63b8bc61f26. The four audited theorems depend only on propext, Classical.choice, Quot.sound.

For a metric space X=A union B with inherited metrics and ordinal bounds alpha, beta on the two Radul dimensions, the theorem is

trasdim X <= min(beta+1+alpha, alpha+1+beta),

where operations are ordinary ordinal operations. It uses no closedness, properness, or distance assumption on A and B.

Proof: allocate disjoint finite scale sets to the two pieces. The covers transported along the subspace inclusions combine without merging families at a scale. Read an obstruction by singleton insertions. Before the first piece becomes feasible use the budget beta+1+rho_A(s); after that, reserve those consumed scales for A and use the remaining scales for B, with budget rho_B(t). Every bad extension decreases the budget. The switch strictly decreases since beta < beta+1. If the second piece becomes feasible, the two covers contradict the obstruction. The abstract accessibility/rank bound from P1004 applies without assuming well-foundedness of X. Swap the pieces to obtain the minimum.

This quantifies the sequential games argument of [Satkiewicz 2013, Theorem 6](https://arxiv.org/abs/1310.1258). Section 3.5 asks for the optimal finite-sum bound. We have an explicit upper bound, NOT an optimality result. For alpha=beta=omega the estimate is omega*2. For finite ranks it gives alpha+beta+1, weaker than the classical maximum bound; hence no universal sharpness claim. A sharper approach would need a way to share scales across the two covers, e.g. metric saturation with careful control of the dependence of the mesh on future scales.

P1004 audit: main [run 48366703183](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183) passed all 21 printed axiom audits and finite tests. The original [Question 1004](https://www.academia.edu/121845275/Problems_from_the_Lviv_topological_seminar) and the finite-set derivative convention in [Wu–Zhu–Radul](https://arxiv.org/abs/2007.07416) match the formal theorem; the weak separation convention is also in Satkiewicz §1.1. This is internal review, not independent peer review. No priority claim for either quantitative bound. The original problem of optimal finite sums remains open in our audit, not asserted to be open in all current literature.
