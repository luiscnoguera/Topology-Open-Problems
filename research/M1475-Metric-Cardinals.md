# m1475: hereditary inclusion orders at larger metric cardinals

Chapter 63, draft p. 678, Q2.5. [Original page](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=688). The question ranges over arbitrary nontrivial spaces of size kappa>c. We prove a structural result for a specific class, not a classification of all such spaces or posets.

## Theorem (ZFC)

Let M be a completely metrizable space of infinite weight lambda, of cardinality kappa=2^lambda. For every A subset M with |A|=kappa, there is a partition A=disjoint union_{i<kappa} A_i with every |A_i|=kappa such that for all I,J subset kappa,

    union_{i in I} A_i embeds homeomorphically into union_{j in J} A_j
    if and only if I subset J.

In particular the embeddability order realizes the inclusion order on P(kappa), which has size 2^kappa, hereditarily on every full-cardinality subset.

### Proof

The Lavrentiev extension theorem for complete metric spaces extends each homeomorphism between arbitrary subspaces to a homeomorphism between G_delta supersets in the ambient spaces. The nonseparable case follows by the same oscillation argument: for a continuous f:D->N with N complete metric, in cl(D) take the intersection over n>=1 of the open regions on which the f-image of D has diameter less than 1/n locally. This G_delta contains D. The limit of f(d_j) for d_j->x in D exists there by completeness, is independent of the sequence, and defines a continuous extension (the diameter bound gives continuity). Since cl(D) is a closed subset of a metric space it is G_delta in the ambient space. Apply the construction to a homeomorphism and its inverse. If the resulting domains are E and F with extensions fbar,gbar, restrict to the G_delta sets E intersect fbar^{-1}(F) and F intersect gbar^{-1}(E). The two compositions agree with the identities on the original dense subsets and hence everywhere on these restricted domains by continuity; their images are contained in the restricted opposite domains. This gives mutually inverse extensions.

There are at most 2^lambda=kappa open sets of M and at most (2^lambda)^aleph0=kappa G_delta sets. Every subspace of M has weight at most lambda and has a dense subset of cardinality at most lambda (choose one point from each nonempty basic open). A continuous map into the Hausdorff space M is determined by its values on a dense set. For each G_delta domain there are therefore at most kappa^lambda=2^lambda possible continuous maps. In total there are at most kappa partial homeomorphisms between G_delta subspaces.

Enumerate requirements (h,i) for every such partial homeomorphism h and label i<kappa, together with kappa distinct size requirements for each label. There are kappa requirements. By transfinite recursion of length kappa assign labels to points of A. At stage beta<kappa let F be the set of assigned points, of size <kappa since each previous step assigns at most two. For requirement (h,i), choose x in A outside F and h^{-1}(F), possible because h is injective and the excluded union has size <kappa. Assign label i to x and also to h(x) if defined and in A. If x=h(x) this is just one assignment. For size requirements assign a fresh point of A to the prescribed label. At the end assign any remaining points an arbitrary label. All blocks have size kappa and remain disjoint. This argument works even for singular kappa: at stage beta the bound is max(aleph0,|beta|)<kappa, not a union of arbitrary <kappa-sized sets.

If I subset J, the inclusion is an embedding. If i belongs to I minus J and an embedding existed, extend it to h as above. The witness x assigned for (h,i) belongs to the source union, so h(x) must be defined and lie in the target union. But the assignment forces h(x) to carry label i, a contradiction. QED.

### An unconditional example above the continuum

Take lambda=beth_omega, the supremum of the finite beth sequence. This is a strong limit cardinal of countable cofinality. The equality lambda^aleph0=2^lambda follows by writing lambda as a union of countably many sets of cardinality lambda_n<lambda: 2^lambda=product_n 2^lambda_n <=lambda^aleph0, while the reverse inequality is immediate. The countable product of a discrete space of size lambda is completely metrizable, has weight lambda and cardinality kappa=2^lambda>c. It therefore satisfies the theorem in ZFC, with no CH or regularity hypothesis.

### Obstruction

For every infinite kappa there is also a nontrivial T1 space of cardinality kappa with no realization of a poset of size 2^kappa: the cofinite space. Every subspace is cofinite and homeomorphism types are determined by cardinality. Its embeddability order is a chain with at most kappa classes. Thus cardinality and nontriviality alone do not determine the realizable orders.

## Scope and provenance

This is the extension of the project construction in [m1474](../solved/m1474/README.md) to the indicated metric cardinals. Lavrentiev extension and the underlying cardinal arithmetic are classical ingredients. The previous Lean label-reflection audit is relevant to the final implication but does not certify the newly written metric extension or cardinal count. No fresh Lean audit or exhaustive priority claim is made here. m1475 remains outside the full resolution ledger.


## Stronger follow-up

[Closed graph core theorem](M1475/README.md) removes metrizability and completeness by using the closure of the graph of a homeomorphic embedding and retaining pairs with unique horizontal and vertical fibres. The previous result is a special case. The new audit was launched but not yet verified; do not count m1475.
