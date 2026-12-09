# P1008 — additive left-invariant metric extension on the abstract free group

## Scope

For any set A with at least two points, choose distinct o,b in A. There is a simultaneous additive and positively homogeneous assignment of genuine metrics d on A to left-invariant metrics on the abstract free group F(A) extending d. For finite discrete compact A this answers the left-invariant extension question affirmatively: the free topological group is discrete. It does not settle the question for general compact metrizable spaces. In fact the particular construction below is continuous only if the generator space is discrete.

## Construction and proof

Define s_d(a)=d(a,o)+d(o,b)>0. Then s_d(a)<=d(a,c)+s_d(c) and d(a,c)<=s_d(a)+s_d(c). For a word of signed letters assign the cost s_d(a) to each letter, but replace each adjacent negative-positive pair a^{-1}c by d(a,c). Such pairs are disjoint because their signs alternate in the specified orientation; each replacement subtracts s_d(a)+s_d(c)-d(a,c)>=0. Define the length of a free group element to be the cost of its unique reduced word.

Concatenating two words can create a new negative-positive pair, so the cost of the concatenation is no greater than the sum. Deleting adjacent inverse letters cannot increase cost. If both neighbors form negative-positive pairs with the deleted pair, the required inequality is exactly the triangle inequality of d. The one-neighbor cases use s_d(a)<=d(a,c)+s_d(c), and the remaining cases use nonnegativity and d(a,c)<=s_d(a)+s_d(c). Hence reducing the concatenation gives subadditivity on the group.

Reversal with sign change preserves both single-letter and pair costs, using symmetry of d. The empty word has cost zero. Each nonempty reduced word has either a positive single-letter cost or a positive pair cost since no adjacent inverse pair with identical generators remains. Thus the length is symmetric and positive away from the identity. The formula D_d(g,h)=length_d(g^{-1}h) gives a genuine left-invariant metric. The reduced word for a^{-1}c when a!=c has cost d(a,c), giving exact restriction. The word, pairing rule and base points are independent of d, and every summand is linear in d, so the assignment is additive and homogeneous.

If A is finite, the finitely many positive single-letter and nontrivial pair costs have a positive minimum, so the metric induces the discrete topology. The free topological group of a discrete space is discrete by its universal property. This topological interpretation is written mathematics; Lean checks the abstract metric properties and the following obstruction, not an identification of the free topological group topology.

## Continuity obstruction for this construction

For a!=c the opposite-order word a c^{-1} has cost s_d(a)+s_d(c), unlike a^{-1}c. In a topological group with continuous generator inclusion, the function c↦length_d(a c^{-1}) is continuous if the assigned length is continuous. The inverse image of (-infinity,s_d(a)) is exactly {a}. Thus every singleton of A must be open. This proves that this particular construction cannot solve P1008 on nondiscrete compacta. It does NOT rule out other assignments.

## Formal verification

[Lean source](LeftWordCost.lean) · [CI 48402179421](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48402179421), commit 9acc9f571a2538ae2574d5a7d88867056be674eb. Twelve printed audits, only propext, Classical.choice and Quot.sound, no sorryAx. Theorems extension_metric, extension_left, extension_add and continuity_forces_discrete are among the audited statements. Homogeneity is checked by extension_smul. The vector and bi-invariant negative results are separately archived in [P1008Vector](../P1008Vector/README.md). No claim of novelty or complete resolution of the compact metrizable case.
