# m633 — Ch. 33 Problem 9: Kelley property of inverse limits

**Visual proof**

- [m633 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/e180fa7f167223b7f07abd6ffca6cd397a71700d/media/proof-series/m633-visual-proof.mp4)

[Draft, printed p.298](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=308). **Necessary-and-sufficient characterization for ordinary sequential compact metric continuum inverse limits.** Pass to stable images S_i (onto bonding system). For every k and epsilon>0 there must exist l>=k, delta>0, M>=l such that at every m>=M, whenever a,b in S_m have l-projections within delta and H_m contains a, a stage continuum L_m containing b has k-projection Hausdorff distance <epsilon from that of H_m. All quantified subcontinua are at finite stages; not an effective finite test.

[Full proof](../../research/PrefixRecovery/README.md#m633-necessary-and-sufficient-criterion-entirely-in-the-stages). Crucially recover compatible projected limits of cofinal stage continua; no arbitrary stage witness is assumed liftable. Compactness and continuity of Hausdorff projections yield compatibility and marked containment. Small weighted-product tails upgrade a sufficiently late coordinate bound to a full bound. Standard inverse-limit and hyperspace results and Ingram's related work credited. No priority claim.

[Local Lean audit 49349958564](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49349958564) at d8323192cffddbd9d13d9372b8b03de55ffd8fad. Four declarations and one independent detector replay passed; global topology written, not formalized end to end.
