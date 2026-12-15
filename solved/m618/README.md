# m618 — Chapter 32 Problem 47

**Visual proof**

- [m618 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ef28bcc856e35ea7dc92c13f3b383e96e932f055/media/proof-series/m618-visual-proof.mp4)

[Draft, printed p.288](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=298). **Affirmative in ZFC**, in fact for n≥2. For each closed zero-dimensional A⊂F_n(X) and B outside A there is a subcontinuum of F_n(X) missing A and containing B in its interior.

[Complete written proof](../../research/CrossingAvoidance/README.md): compact zero-dimensional sets in a product of two nondegenerate continua admit finite disjoint closed thickenings of arbitrarily small diameter. A two-coordinate crossing lemma (finite chains and Poincaré–Miranda) prevents such obstacles from separating opposite faces when the transverse factor has larger diameter. Boundary bumping supplies these transverse continua uniformly near the marked point. The resulting component of the compact complement contains a neighborhood and avoids the forbidden set. Apply this product theorem to X^n and transport through the finite-fibre quotient q:X^n→F_n(X). The preimage of the forbidden set is compact zero-dimensional; finitely many lifted continuum neighborhoods have connected union of images through B, and closedness of q gives an open neighborhood inside that union. The singleton X case is immediate.

Credit A. Illanes and J. M. Martínez-Montejano, *Zero-dimensional closed set aposyndesis and symmetric products*, Houston J. Math. 37 (2011), 1333–1346, [journal abstract](https://www.math.uh.edu/~hjm/Vol37-4.html). The project supplies a direct crossing and quotient proof of their affirmative answer; no historical priority claim.

[Local Lean audit 49373334361](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49373334361) at 36dcce34a452b28fbbd87ac30993d931e8f16eb4: three declarations and independent detector replay passed. The complete topological proof is written, not formalized end to end.
