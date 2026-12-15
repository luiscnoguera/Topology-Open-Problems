# P22 — Souslin spaces hereditarily paracompact off the diagonal

**Visual proof**

- [m21 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/56cdb5471b65d49c844885f74138968b841286fa/media/proof-series/m21-visual-proof.mp4)

## Final Lean verification

[`P22_book`](../../research/lean-completion/P22Book.lean#L259) verifies the final equivalence. Lean proves hereditary paracompactness of the square; the ordered branch-space model and the tree/Souslin-hypothesis equivalence remain explicit mathematical parameters. [Successful audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137321902/job/151154004857).

## Resolution in the literature

Chapter 1, Question 13 (second question, marginal number 22), Bennett and Lutzer, *Open Problems in Topology II* (2007), printed p. 5: can a Souslin space be hereditarily paracompact off its diagonal? [Original preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf).

**Equivalent to the existence of a Souslin tree (and hence to failure of the Souslin hypothesis).** Conditional on a Souslin tree, Proposition 4.3 of *Lines, Trees, and Branch Spaces* ([paper](https://www.math.wm.edu/~lutzer/drafts/TreesLinesBranchSpaces.pdf)) gives a Souslin space whose entire square is hereditarily paracompact. The proof is attributed there to Gary Gruenhage. Conversely, an example is a Souslin space, so the usual Souslin line/tree equivalence gives the necessary set-theoretic condition. This is not an unconditional affirmative theorem of ZFC; the existence is independent in the usual relative-consistency sense.

## Reconstructed mechanism

The published construction modifies a Souslin tree so that immediate successors are ordered like the integers, and uses its ordered branch space with clopen cylinder sets. For an open region in the square, consider admissible cylinder rectangles lying within members of its open cover. Minimal pairs in the coordinatewise tree order form an antichain. The rectangles of this antichain that meet one fixed rectangle have one coordinate below the corresponding coordinate of the fixed rectangle. Countable predecessor sets and countable tree antichains imply only countably many such pairs. This yields a star-countable open refinement. The published proof then obtains paracompactness.

## Formal reconstruction status

[Lean source](../derived/RelationalCertificates/RelationalCertificates.lean), namespace `MinimalRectangles`, five new audited theorems: slice_countable, slice_countable_snd, compatible_neighbors_countable, minimal_below, star_countable_rectangle_refinement. CI [48446470147](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48446470147) green; source blob e9ea9684bd0489ac01621f647024b2f9545e87f3; standard axioms only. The abstract minimal-rectangle mechanism is verified. The branch-space construction, Souslin tree equivalence and final paracompactness upgrade are literature results, not fully formalized here.

Classification: **resolved by prior literature, conditional equivalence / independent**, final formal transfer with explicit classical dependencies (see above).

The follow-on `StarComponents` reconstruction is also verified (CI 48448053441): countable compatibility neighborhoods yield countable graph components and clopen blocks. This reduces local finiteness upgrade to countable-cover refinements on regular clopen pieces; full branch-model reconstruction remains pending.

The countable clopen-component refinement upgrade is verified in `StarComponents.locally_finite_of_shrunk_star_countable`, CI 48449352359. For a regular space, shrink each neighborhood inside a given cover, take a star-countable refinement of the shrunk cover and assign original cover members containing the closures; the new theorem yields a locally finite open refinement. Together with the minimal-rectangle construction this checks the core refinement proof, while the Souslin branch-space construction and application of its tree basis are imported from the published paper.
