# m621 — A noncontractible continuum with a marked-pair deformation retract

[Watch the visual proof (English)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/2c2645c80e30035b25b83e05926cc05fb7e13c5a/media/proof-series/m621-visual-proof.mp4): deform the pair by sliding its sum at fixed product (45 s).

**Chapter 32, Problem 50**, printed p.289, draft PDF p.299. [Original locator](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=299).

**Answer: negative in ZFC.** Take X=S^1 and any p in X. The pair-to-product-and-sum embedding J({z,w})=(zw,z+w) (repeated roots for singletons) identifies F_2(S^1) with a compact family of line segments over S^1. On the fibre with product v, interpolate the sum to p+v/p. Explicitly J(H({z,w},t))=(zw,(1-t)(z+w)+t(p+zw/p)). Fibre convexity gives an admissible pair throughout. This fixes every pair containing p and lands in {p,v/p}; X is not contractible by its fundamental group. Thus the implication fails even for strong deformation retracts.

[Complete proof, including well-definedness and continuity](../../research/InvariantRelative/Proofs.md#3-m621--full-written-negative-answer-in-zfc). [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49320234107) (direct and detector jobs passed); the Lean kernel certifies interval interpolation, boundary identities and stopping continuity, not the entire circle topology. Credit H. R. Morton, *Symmetric products of the circle* (1967), and the original question of Pellicer-Covarrubias (2004). No historical priority claim.
