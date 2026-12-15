# m1566 — Stratifiability of a complement function space

**Visual proof**

- [m1566: A nonstratifiable complement function space](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6fefa5dc7617a21e14623461e824f54c3a20d456/media/proof-series/m1566-visual-proof.mp4)


**Ch. 66 Question 4.1**, draft p. 726 (printed p. 716), marginal m1566. [Original locator](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=726).

**Answer:** negative in ZFC for lambda-spaces. For the alternative bound |X| < b, the universal assertion is equivalent over ZFC to b = aleph_1 (hence relatively independent of ZFC).

[Complete written proof](../../research/PolishRecovery/README.md#m1566-negative-for-lambda-sets-in-zfc-cardinal-restricted-universal-assertion-equivalent-to-baleph_1): recursively build a strictly eventual-increasing omega_1 chain in Baire space, prove every countable subset is relatively G_delta by separating its bounded initial segment, and embed into Cantor space. The uncountable lambda-set cannot contain a nonempty perfect compact subset, so cannot be F_sigma. Its complement is not Polish, and its Ck is not stratifiable by Reznichenko (2008). If b = aleph_1, all sets of size < b are countable and their complements are Polish; if b > aleph_1, the same counterexample has size < b.

**Credits:** Reznichenko, DOI 10.1016/j.topol.2007.04.030; classical lambda-set results of Rothberger. No claim of priority. [Successful Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49311578608) verifies the local diagonal and closed-tail kernels, with independent detector replay. The transfinite and topological steps and relative consistency are written, not fully formalized.
