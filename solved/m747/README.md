# m747 — A dendroid with a non-Borel endpoint set

**Visual proof**

- [m747: Non-Borel endpoints by Cantor folds](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/72b37e6c76409679b618d5fe85f3c57453a43bae/media/proof-series/m747-visual-proof.mp4)


**Chapter 35, Problem 49**, printed p.333, draft PDF p.343. [Original statement](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=343).

**Answer: affirmative in ZFC.** Choose a continuous surjection f:C→C of Cantor space and a G_delta set G with non-Borel image. Fold initial positive intervals to negative stem intervals with a positive radius exactly on C minus G, then glue equal negative heights over each f-fibre. Saturated cuts ensure every subcontinuum contains the canonical arcs, so the quotient is a dendroid. On the compact transversal of stem tips its endpoint set corresponds precisely to C minus f(G), not Borel. Hence the endpoint set cannot be G_delta_sigma_delta.

[Full construction and proof](../../research/LabelledFolds/README.md#m747-problem-49-affirmative). Credit Nikiel–Tymchatyn (1991), Example 5, DOI 10.4064/fm-138-2-139-146. No priority claim. [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49324494279): local cut kernels compiled and detector replayed; not an end-to-end formalization of the continuum or analytic non-Borel set.
