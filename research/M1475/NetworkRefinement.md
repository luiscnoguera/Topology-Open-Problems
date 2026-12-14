# m1475 — Closed-graph carriers at higher cardinalities

Chapter 63, draft p.678, Q2.5 (m1475), asks which orders of size 2^κ can be realized under homeomorphic embeddability of subsets of an arbitrary nontrivial space X of size κ>c. [Original](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=688). New sufficient condition, not a classification for every X; no full marginal counted.

## Closed graph recovery lemma

Let X,Y be Hausdorff spaces, A⊆X, and e:A→Y a homeomorphic embedding. Let C be the closure in X×Y of its graph. Write R(C) for the pairs (x,y)∈C such that C∩({x}×Y)={(x,y)} and C∩(X×{y})={(x,y)}. This is a partial bijection and contains the graph of e.

Indeed for a∈A, y≠e(a), choose disjoint open neighborhoods V of e(a) and W of y. Continuity in A gives an ambient open U containing a with e[U∩A]⊆V. The rectangle U×W misses the graph, so (a,y) is not in C. Thus the vertical fiber at each a∈A is singleton. Apply the same argument to the inverse on e[A], using the coordinate swap (a homeomorphism of the ambient products), for the horizontal fiber at every e(a). No continuity of R(C) is needed.

Consequently if X is Hausdorff and the number of closed subsets of X² is at most |X|=κ, there is a family of at most κ partial injections on X extending EVERY homeomorphic embedding between arbitrary subspaces. No completeness or separability is used. In particular this applies when X has an infinite network of cardinal λ and |X|=2^λ: products of network sets give a network of size λ for X², every open set is a union of network sets, so there are at most 2^λ closed sets.

## Hereditary partition theorem

Under this hypothesis, every A⊆X of size κ has a partition (A_i:i<κ) with each |A_i|=κ such that, for all I,J⊆κ,

    union_{i∈I} A_i embeds into union_{j∈J} A_j  iff  I⊆J.

Proof: let H be the family of partial injections recovered above. Enumerate the requirements (h,i)∈H×κ and (i,α)∈κ×κ in κ stages. At each stage fewer than κ points are assigned, since at most two points were assigned per earlier stage. For (h,i) choose x∈A outside the assigned points F and outside h^{-1}[F] (where h is defined). The excluded union has size <κ by injectivity; this argument remains valid for singular κ. Assign x label i, and if h(x) is defined and belongs to A, assign h(x) the same label. For (i,α) choose a fresh point with label i. Assign leftovers arbitrarily. For any embedding from the I-union into the J-union, its graph is extended by some h∈H. If i∈I\J, the requirement (h,i) gives a witness in the source whose image is either undefined, outside A, or belongs to A_i. Each alternative contradicts the embedding. Inclusion in the other direction supplies the identity embedding.

Thus every such A contains an induced copy of the full inclusion order P(κ) in its embeddability quotient; its width and cardinality are 2^κ, even restricting to subsets of cardinal κ (fix a compulsory block and choose exactly one from each of κ pairs of other labels).

## Consequences for the original question

For any infinite λ with 2^λ>c, the Cantor cube X={0,1}^λ has cardinal κ=2^λ and a base of size λ. It therefore realizes P(κ), and every poset of size 2^κ that order-embeds into P(κ); in particular antichains of that size. The same is true inside every subset of X of size κ. This does not say that P(κ) is universal for all posets of size 2^κ. It also does not apply to every X: discrete X has embeddability determined by cardinality and cannot realize any two-element antichain. This is a new sufficient condition answering a substantial class of instances of Q2.5; arbitrary spaces and remaining posets are not classified.

For m1474, the closed graph argument replaces Lavrentiev and extends its first theorem to every Hausdorff space of cardinal c with countable network, including non-Polish spaces. The known global representation theorem of McCluskey–McMaster–Watson (1999), and the earlier project proof in [m1474](../../solved/m1474/README.md), remain credited; no priority claim. A targeted search for the closed-graph carrier strengthening did not establish an exact antecedent, but the literature search is not exhaustive.

## Audit boundary

Lean checks the graph-closure uniqueness lemma for a continuous map defined on a subspace, the recovered relation's forward/backward uniqueness and its extension property. The detector searches the closure exclusion step, then replays its returned term independently. Cardinal recursion is a written proof, not end-to-end Lean. Direct kernel compiled successfully in run [49173044521](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173044521); automatic detector abstained. Focused retry [49173436793](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173436793) passed replay and detector at `8bed316ce368087ab4a312a690152bc70795b08c`. The prover replayed `vertical_unique`, `recovered_forward`, `recovered_backward`, and `recovered_extension`; the focused detector returned `closure_minimal h hB` for `graphClosureExclusion`, independently compiled with the closed-superset premise explicit. The original unsplit automatic probe remains an abstention. Only the standard Lean axioms occurred. Separate equivalent graph-core audit [49173244200](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173244200) passed both jobs.
