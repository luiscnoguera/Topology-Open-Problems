# m705 — Chapter 35 Conjecture 3.7

**Visual proof**

- [m705: The finite-branch conjecture](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/863ace3fa72c4e3fed83ab3a756af421da2fcdd7/media/proof-series/m705-visual-proof.mp4)


[Draft statement, printed p.325](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=335). **Answer in ZFC:** a dendrite is isolated with respect to monotone surjections exactly when it has finitely many branch points. The conjecture is affirmative; this is the same classification as m704, not another independent theorem.

[Complete shared proof](../../research/BranchSkeleton/README.md): for monotone-equivalent dendrites with finite branch sets, each target branch fibre contains a source branch point by the median argument. Both maps therefore induce bijections of the branch sets. The valence inequalities along finite cycles force equality, and arc betweenness is recovered in both directions. The finite branch skeleton and matching terminal arms determine the homeomorphism type; the arms form null families, so gluing is continuous even for infinite valence. The reverse direction uses the published Theorem 8.1 for arbitrary infinite branch sets.

Credit V. Martínez-de-la-Vega and C. Mouron, *Monotone Classes of Dendrites*, Canadian Journal of Mathematics 68 (2016), 675–697, DOI https://doi.org/10.4153/CJM-2015-027-1. The project supplies a direct finite-direction proof; the infinite-direction theorem is not re-proved. No priority claim.

[Local Lean audit 49332110056](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49332110056) at fe9c63ff081df4f2cc49113823bc2647446dc2fc. Three local declarations and independent detector replay passed; no full formalization.
