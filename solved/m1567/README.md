# m1567 — Productivity of Ck-stratifiability

**Visual proof**

- [m1567 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/e180fa7f167223b7f07abd6ffca6cd397a71700d/media/proof-series/m1567-visual-proof.mp4)

**Ch. 66 Question 4.2**, draft p. 726 (printed p. 716), marginal m1567. [Original locator](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=726).

**Answer:** affirmative in ZFC for all three clauses: finite products, countable products, and multiplication by a Polish space (all spaces in the section are separable metrizable).

[Complete written proof](../../research/PolishRecovery/README.md#m1567-affirmative-in-zfc-all-clauses): use Reznichenko's equivalence to recover Polish domains. With compatible complete metrics d_n, the weighted sum of min(1,d_n), with weights 2^(-n-1), is a complete compatible product metric; finite-coordinate basic opens form a countable base. Apply the equivalence again. Finite products and mixed Polish products follow directly; the empty product and empty factors are covered.

**Credits:** Gartside–Reznichenko (2000), Reznichenko (2008), DOI 10.1016/j.topol.2007.04.030, and the classical complete product construction. No claim of priority. [Successful Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49311578608) independently compiles the general countable Polish product theorem. The function-space characterization is a published input, not a Lean theorem here.
