# m1585 — connected k-spaces and connected locally compact paracompact sources

**[Watch the visual proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/b9e0dc8a5115b266a717d39c4f5fffc14cee1951/media/proof-series/m1585-visual-proof.mp4)** (44 s, English).

Negative in ZFC. Direct transfer of the classical compact-exhaustion argument; no novelty priority claim.

Book: Chapter 68, Question 5, draft p.727, marginal 1585, [PDF page 737](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=737). All spaces in the chapter are Hausdorff. The question asks whether every connected k-space is a quotient image of a connected paracompact locally compact space.

## Proof

Take the connected metrizable (hence k-) space Y = R^N with product topology. It is path connected by coordinatewise linear interpolation. Suppose X is a connected, locally compact, paracompact Hausdorff space with a continuous surjection f:X→Y.

The classical compact-exhaustion theorem says X is sigma-compact. Here is the proof, using the finite-reachability mechanism (compare the project's finite-prefix recovery in P28, but not an application of its order classification). Choose a locally finite open cover (U_i) with each closure compact: refine the cover by relatively compact open neighborhoods using paracompactness. Discard empty sets. A compact set meets only finitely many members of a locally finite family. Hence each U_i intersects only finitely many U_j. Fix one i0 and take successive finite graph neighborhoods in the intersection graph. The union of the graph component's open sets and the union of the remaining open sets are disjoint open sets covering X. Connectedness makes the latter empty. Each finite graph neighborhood is finite, so the countably many compact closures in this component cover X. This proves sigma-compactness. The result is classical (see e.g. E. Lerman, Math 535 lecture 28, [course notes index](https://lerman.web.illinois.edu/535/f21/535f21hw.html)); the proof above is explicit.

Continuous images of sigma-compact spaces are sigma-compact, so Y would be a union of compact K_n. For each n the nth coordinate projection of K_n is compact in R, hence bounded above by b_n (use any bound for an empty set). Set x_n=b_n+1. The single point x=(x_n) is outside every K_n, contradiction.

This proves more than failure of a quotient map: no continuous surjection with such a source exists. No separability restriction on either source or target was assumed. The diagonal argument is the compact-exhaustion analogue of the project's P1012 witness exclusion: extract one coordinate obstruction for each compact candidate and retain them all in one witness.

Literature check: Lin and Zheng, *The k-quotient images of metric spaces*, Commun. Korean Math. Soc. 27 (2012), 377–384, DOI 10.4134/CKMS.2012.27.2.377, introduction, cites Zheng's result about k-connected spaces with point-finite k-systems as a partial answer to a related question. It does not supply this exact unrestricted conclusion in the inspected text. We make no claim of priority for this elementary counterexample. The restriction "paracompact" in the actual book question is essential to this argument.

Formal boundary: SigmaObstruction.lean contains the diagonal and continuous-surjection obstruction. The classical compact-exhaustion proof and the connected metrizable structure of the countable real product are written. Strict replay [CI 49150416544](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49150416544), job 151195794588, at source `3a355687ccfd5a383da5516f21959ec8917698c9`, passed all three named declarations: `diagonal_escape`, `not_sigma_compact`, `no_sigma_source`. Only propext, Classical.choice, Quot.sound; no sorryAx. Reproduce with `bash solved/m1585/check.sh`. The separate detector probe is prepared but has not been run; no discovery claim.
