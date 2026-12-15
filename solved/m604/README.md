# m604 — Chapter 32 Problem 33

**Visual proof**

- [m604 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/d1341db78da2a870cbaf1735f6e557b1e843432c/media/proof-series/m604-visual-proof.mp4)

[Original draft, printed p.286](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=296). **Affirmative in ZFC.** A hereditarily unicoherent metric continuum can have a nonunicoherent second symmetric product.

[Complete common-witness proof](../../research/CyclicCoverRecovery/README.md): take a tower of cyclic prime graph covers of a two-loop bouquet preserving a primitive circle degree. Fair scheduling of independent classes provides missing-edge covers forcing all proper subcontinua to be nowhere dense and phase-incompatibility covers forcing connected intersections. The resulting one-dimensional continuum satisfies both hypotheses. Primitivity implies aperiodicity; synchronized forward and reverse walks make product phase fibres connected at each stage. Compact inverse-limit recovery and the swap quotient give a monotone surjection F_2(X)→S¹. Preimages of two closed semicircles are connected, cover the space and have disconnected intersection. Thus F_2(X) is not unicoherent.

Credit E. Castañeda for posing the questions and earlier unicoherent example (Topology Proceedings 23 (1998), 61–67); classical graph covering and continuum theory inputs are specified in the manuscript. No priority claim; independent external review invited.

[Shared local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49393730913) at 8b65ca7552284b9ccde4908dbe380000d9ad60bd: three algebraic declarations and independent closedness detector replay passed, as did the scanner. Global topology is written, not fully formalized. Previous cancellation-detector abstention retained in audit history. Separate exhaustive nonzero-phase test passed locally on 456 labelled connected graphs.

Companion: [m603](../m603/README.md) uses exactly the same continuum.
