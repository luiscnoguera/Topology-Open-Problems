# Batch 02 — metric covers and group networks

The exact original scopes are recorded in [the ledger](../review.tsv) from the [Chapter 4 draft](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=38). Compact maps here have compact fibers, not necessarily compact lifts of all compact sets.

## Q15 (draft m100–m101): both conclusions are published

[Liu–Lin 2010, Corollary 3.3](https://doi.org/10.1016/j.topol.2010.04.010) proves that sequential topological groups with point-countable k-networks are paracompact. Both alternatives in the book attain those same two hypotheses:

1. A σ-compact-finite k-network is point-countable, by testing singleton compacta. On each compact subspace its nonempty traces form a countable network: each layer has finitely many surviving sets, and the k-network property restricts by pulling back the ambient open set. Compact Hausdorff countable-network spaces are metrizable. Since the group is a k-space by hypothesis, it is sequential. Alternatively [Gruenhage–Michael–Tanaka 1984, Corollary 3.4](https://msp.org/pjm/1984/113-2/pjm-v113-n2-p04-s.pdf#page=8) gives sequentiality directly.
2. A determining point-countable cover by metrizable subspaces gives a quotient map from their metrizable topological sum. Fibers are countable discrete, hence separable; applying Gruenhage–Michael–Tanaka Theorem 6.1 with Corollary 2.3 gives a point-countable k-network. A quotient of the metrizable sum is sequential.

Paracompactness implies the second requested conclusion, meta-Lindelöfness. This is a literature identification with an explicit two-case bridge, not a new paracompactness theorem.

## Scope checkpoints

For Q14 a countable closed metrizable cover is enough here: compress the pointwise and closed-set metric neighborhoods countably; take the union of countable layers of locally finite closed networks for the σ-space claim; and each metrizable carrier is subparacompact, so closed refinements in the closed carriers furnish a σ-discrete closed refinement in the whole space. An arbitrary compact-fiber quotient of a locally compact metric space does not give those countably many closed carriers by the P82 construction. See [Tanaka, Remark 8](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1531-14.pdf), distinguishing map classes.

For Q19, [Liu–Lin, Theorem 2.8 and Corollary 2.9](https://www.researchgate.net/publication/226697814_On_the_Countable_Tightness_of_Product_Spaces) give a precise locally cosmic criterion when the point-countable k-network can use cosmic pieces and cover certain stronger source classes. In Q19(1), separable metrizable carriers suffice by taking the countable union of their countable networks and passing to a product network, but separability is not stipulated. These are restricted statements.

[Lean replay](CompactTraces.lean) checks finite-to-countable trace recovery and the ambient G-delta gluing step. Pinned detector 16f177a recovered `Finite.countable (Finite.image (fun A => A ∩ K) h)` in six attempts; the search-free proof is independently checked.
