# m756 — Chapter 36 Problem 3.13

**Visual proof**

- [m756: Junction and pseudo-arc orbits](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/72b37e6c76409679b618d5fe85f3c57453a43bae/media/proof-series/m756-visual-proof.mp4)


[Draft statement, printed p.341](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=351). **Answer: affirmative in ZFC.** There exists a half-homogeneous indecomposable circle-like continuum.

[Complete written reconstruction](../../research/MarkedBlocks/README.md): take cycles of endpoint-collapsed arcs of pseudo-arcs indexed modulo 2^n and form their compatible inverse limit. Its projection onto the dyadic solenoid is atomic, with singleton junction fibres and nondegenerate pseudo-arc fibres elsewhere. Atomicity and the indecomposability of the solenoid yield indecomposability. Compatible rotations and block automorphisms give transitivity on each of the two point types. The existence of a proper nondegenerate terminal subcontinuum through a point distinguishes the types intrinsically, hence there are exactly two orbits. The classical marked-block circle-like construction supplies circle-likeness.

Credit P. Pyrih and B. Vejnar, *Half-homogeneous indecomposable circle-like continuum*, Topology Appl. 160 (2013), 56–58, DOI https://doi.org/10.1016/j.topol.2012.09.015, and J. P. Boroński's independent answer (same journal and year, pp.59–62). Classical arc-of-pseudo-arcs and lifting results are cited in the manuscript. This is a reconstruction with an explicit terminal-fibre argument, not a historical priority claim.

[Local Lean audit 49336672419](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49336672419) at 3e443c4e521be3d0c86dd06a35ab9810c425bbc6: four declarations and one independent detector replay passed. The full topological argument is written, not formalized end to end.
