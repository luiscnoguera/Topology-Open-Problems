# m606 — Chapter 32 Problem 35

**Visual proof**

- [m606 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ef28bcc856e35ea7dc92c13f3b383e96e932f055/media/proof-series/m606-visual-proof.mp4)

[Draft, printed p.286](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=296). **Affirmative in ZFC.** A planar neighborhood of the maximal element X of C(X) implies a 2-cell neighborhood.

[Complete written reconstruction](../../research/NormalizedCharts/README.md): choose a planar upper Whitney band. Explicit hit/avoid neighborhoods give aposyndesis, and the cited planar and upper-hyperspace results give local connectedness of the band. Its bottom level is locally connected by compactness, strict Whitney monotonicity and unions of small connected families. For paths in that level, the union over a sliding parameter window lifts to nearby higher levels; strict monotonicity makes the resulting set unique even if the window endpoint is not. This transports any triod to every sufficiently close higher level, contradicting Moore's planar triod theorem. The nondegenerate locally connected triod-free level is an arc or circle, and the cited Whitney-level criterion produces a 2-cell neighborhood.

Credit S. López and N. Ordoñez, *Continua X for Which C(X) Has a Plane Neighborhood at the Top*, Topology Proceedings 44 (2014), 151–159, Theorem 5.1, and the classical inputs specified in the manuscript. This is a reconstruction of their result, not a priority claim.

[Local Lean audit 49378433891](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49378433891) at 02a2589d5fb5a5b9b6afad746802487fccdffb45: verifies strict-level equality and shared chart lemmas; independent detector replay succeeded. The global hyperspace and planar topology is written or cited, not fully formalized.
