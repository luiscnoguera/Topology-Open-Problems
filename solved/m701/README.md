# m701 — Chapter 35 Problem 13

**Visual proof**

- [m701: Periodic points and Cantor recurrence](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/863ace3fa72c4e3fed83ab3a756af421da2fcdd7/media/proof-series/m701-visual-proof.mp4)


[Draft statement, printed p.324](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=334). **Negative in ZFC.** Already for the tree [0,1] there is a continuous self-map F with countably infinitely many periodic points and continuum-many nonwandering points.

[Complete digit-and-gap construction](../../research/CantorOrbits/README.md): extend the binary odometer on the ternary Cantor set by affine interpolation on each complementary interval. All Cantor points are recurrent and nonperiodic. At depth n, labels cycle modulo 2^n; a periodic point cannot leave the union of depth-n gaps because the level-(n+1) basic intervals are forward invariant. Gap coordinates are unchanged at all nonwrap steps, and the wrap is s ↦ 2-7s/3. Its fixed point 3/5 lies in the gap; no positive power has any other fixed point. Thus each gap has exactly one periodic point, of least period 2^n. There are countably many gaps, and the Cantor set lies in Omega(F), proving strict cardinal inequality.

Credit Peter Collas and David Klein (1994), DOI https://doi.org/10.5169/seals-61113, Theorem 1.1, and the antecedents they cite. This is a written reconstruction and transfer of the classical example, not a newly discovered map.

[Local Lean audit 49326669599](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599) at fc6b3a45b01d2f1b34942de0444cc81da38cc9f6. Four shared declarations and independent detector replay passed; full proof written, not formalized end to end. No priority claim.
