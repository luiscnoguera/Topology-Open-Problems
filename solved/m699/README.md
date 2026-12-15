# m699 — Chapter 35 Problem 11

**Visual proof**

- [m699: Odometer transport into an arc](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/863ace3fa72c4e3fed83ab3a756af421da2fcdd7/media/proof-series/m699-visual-proof.mp4)


[Draft statement, printed p.324](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=334). **Structural characterization in ZFC for the literal printed OmegaP definition:** only the singleton dendrite if allowed; otherwise no dendrite. The draft defines OmegaP by Omega(f)=P(f) for every continuous self-map, not by Omega(f)=cl(P(f)).

[Common interval witness and full argument](../../research/CantorOrbits/README.md): the classical affine extension of the dyadic odometer has recurrent nonperiodic points on the Cantor set. Each nondegenerate dendrite contains an arc A and has a continuous first-point retraction onto A. Transport the interval witness to A, then compose with the retraction and inclusion. Every iterate on A agrees with the original witness, so its recurrent nonperiodic points remain recurrent and nonperiodic in the dendrite. This rules out the required universal equality. For a singleton every point is fixed and nonwandering. No conclusion for a different closure-based definition is asserted.

Credit Peter Collas and David Klein (1994), DOI 10.5169/seals-61113, classical dendrite retraction theory, and the antecedents credited in their paper. The project contribution is the explicit written reconstruction and transfer to this exact draft formulation.

[Local Lean audit 49326669599](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599) at fc6b3a45b01d2f1b34942de0444cc81da38cc9f6. Four shared declarations and independent detector replay passed; full proof written, not formalized end to end. No priority claim.
