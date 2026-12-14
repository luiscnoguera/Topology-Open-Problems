# m1055 — Penrose tiling space has finite polyhedral shape

**Literature-only answer: affirmative.** Chapter 46, Question 2, draft marginal m1055, printed draft p. 462 (PDF p. 472). The [book page](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=472) was visually checked. It asks whether the Penrose tiling space has the shape of a polyhedron.

## Exact published answer

Alex Clark and John Hunton, *Tiling spaces, codimension one attractors and shape*, New York J. Math. 18 (2012), 765–796, [Definition 2.4 and Remark 2.5, p. 772](https://nyjm.albany.edu/j/2012/18-40p.pdf#page=8) define stability as shape equivalence to a finite polyhedron. Their [Remark 5.3, p. 791](https://nyjm.albany.edu/j/2012/18-40p.pdf#page=27) explicitly credits Kalugin with proving stability of the Penrose tiling space.

Primary source: P. Kalugin, *Cohomology of quasiperiodic patterns and matching rules*, J. Phys. A 38 (2005), 3115–3132, [DOI](https://doi.org/10.1088/0305-4470/38/14/004); [preprint](https://arxiv.org/pdf/math-ph/0407076), Corollary 2, pp. 6–7, and Appendix. Kalugin constructs the continuous hull as an inverse limit of compact metric completions X_r of cut tori. Beyond a finite radius the bonding maps are homotopy equivalences. The appendix identifies the homotopy type of these stages with the complement of a finite polyhedral arrangement in a torus, which retracts onto the compact polyhedron obtained by removing the interior of a PL regular neighborhood. Thus the tail stabilizes in the homotopy category, giving finite polyhedral shape by the inverse-limit criterion in Clark–Hunton Remark 2.5. Kalugin treats Penrose tilings explicitly in §6.

This is shape equivalence, not a homeomorphism of the tiling hull to a finite polyhedron, nor a conclusion drawn merely from equality of cohomology groups. It answers the exact book question affirmatively.

## Attribution and verification

Kalugin owns the published proof; Clark–Hunton explicitly identify the result with the shape property in question. The original book page, Kalugin's Corollary 2, and Clark–Hunton's Definition 2.4 and Remark 5.3 were visually checked. No project proof, historical priority claim, or new Lean certification of Kalugin's theorem is asserted. The project records this as literature-only, independently of m1056.
