# Finite ambient compactness for pseudometric extension operators

Verified at df3f1785afdd4e7884b1763bd593fa4dceb0b0fd, [CI 48389439864](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48389439864). Three audited theorems, no sorryAx.

Fix A in X and C>=0. For each Lipschitz pseudometric p choose a nonnegative Lipschitz bound L_p. All possible bounded extensions take their values in compact intervals [0,C L_p d_X(x,y)]. Take their product over p,x,y with the product topology. For each finite ambient set B, the restriction, symmetry, nonnegativity, triangle, additivity, positive homogeneity and Lipschitz-bound requirements on B define a closed set. These sets decrease under inclusion of B. Finite feasibility in the compact product follows by using the witness for the union of finitely many B, setting coordinates outside B or outside the admissible cone to zero. Compactness yields a single global witness. If A is finite, it suffices to test finite B containing A.

The proof does not reduce the domain A itself to finite sets, or prove a comparison with scalar extension norms. The local operators still act on the entire cone of Lipschitz pseudometrics of the fixed A. For finite A and finite B containing A, the local condition is equivalent to an ordinary finite-pair extension by restriction/zero padding.

[Lean](ExtensionCompactness.lean). Theorem names: patch_finite, kernel_finite_ambient_iff, kernel_finite_pairs.
