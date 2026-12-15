# m624 — Chapter 32 Problem 53

**Visual proof**

- [m624 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ef28bcc856e35ea7dc92c13f3b383e96e932f055/media/proof-series/m624-visual-proof.mp4)

[Draft, printed p.289](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=299). **Affirmative in ZFC:** every nondegenerate metric continuum P is the remainder of an uncountable family of pairwise nonhomeomorphic metric compactifications of the ray.

[Complete written construction](../../research/RayExcursion/README.md): the ray and its endpoint are intrinsic, so a homeomorphism transports ordered visits to separated neighborhoods. Fixed polygonal tours visit successively finer nets of P; extra oscillations near a proper subcontinuum avoid a third marked neighborhood. Against any countable list of compactifications, the A,C alternation bound confines the preimage of each target prefix to a finite source interval, while the A,B alternation count is chosen to exceed its uniform-continuity budget. A countable list cannot exhaust the homeomorphism types. No continuum-sized conclusion is claimed here.

Credit V. Martínez-de-la-Vega and P. Minc (2014), DOI https://doi.org/10.1016/j.topol.2014.04.018; the stronger continuum-sized result is due to P. Minc (2016), DOI https://doi.org/10.1016/j.topol.2016.01.001. No historical priority or difference from the unavailable full published argument is asserted.

[Audit 49363491749](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49363491749) at 07ff91d171c358ae4b860be3060272ab534455b8: three local Lean declarations and independent detector replay passed. The full compactification and diagonal argument is written, not formalized end to end.
