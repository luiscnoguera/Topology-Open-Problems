# m1511 — A continuous interval-valued function surjective on every fibre

**Visual proof**

- [m1511: A continuous interval coordinate on each fiber](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6fefa5dc7617a21e14623461e824f54c3a20d456/media/proof-series/m1511-visual-proof.mp4)


**Affirmative in ZFC.** Chapter 65, Problem 3.2, draft p.696, [PDF page 706](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=706). The book identifies this with Problem 3.1; the reference to 2.1 is an apparent cross-reference typo.

[Complete shared project proof](../m1510/README.md): recursively split open sections using the credited Gutev–Valov result, recover every binary pattern in each compact fibre and sum the scalar observations uniformly. This directly constructs the requested continuous function, avoiding the light-map construction and Tietze extension of the published proof. [Lean source](../m1510/M1510Binary.lean) · [Successful audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637). The classical splitting and decoder are written dependencies, not fully formalized in Lean.

Credit: Gutev and Valov, *Open maps having the Bula property*, Fundamenta Mathematicae 205 (2009), 91–104, [DOI](https://doi.org/10.4064/fm205-2-1), Proposition 5.2 and Theorem 5.1. The published result precedes this project reconstruction. No historical priority claim.
