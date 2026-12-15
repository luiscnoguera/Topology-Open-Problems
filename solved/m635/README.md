# m635 — Ch. 33 Problem 11: stationary 2-cell inverse limit

**Visual proof**

- [m635 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/e180fa7f167223b7f07abd6ffca6cd397a71700d/media/proof-series/m635-visual-proof.mp4)

[Draft, printed p.299](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=309). **Negative in ZFC.** No single upper semicontinuous compact-valued bonding function on the interval yields a 2-cell as its inverse limit. If the limit were a disk, every fibre at an interior first-coordinate value would separate it and contain a nondegenerate continuum. At the first varying coordinate, deleting the fixed prefix gives a homeomorphism from a fibre slice onto an interval slice of the entire limit. This transports an open disk into each fibre. Invariance of domain and second countability contradict this. Surjectivity not assumed: use the actual first-coordinate image.

[Complete reconstruction](../../research/PrefixRecovery/README.md#m635-negative-answer-by-stationary-tail-splicing). Credit Van C. Nall, *Inverse Limits with Set Valued Functions*, Houston J. Math. 37(4) (2011), 1323–1332, https://scholarship.richmond.edu/mathcs-faculty-publications/13/, and Ingram–Mahavier (2012), Theorem 186. Dimension and invariance-of-domain inputs are written; no priority claim.

[Local Lean audit 49349958564](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49349958564) at d8323192cffddbd9d13d9372b8b03de55ffd8fad. Four declarations and one independent detector replay passed; global topology written, not formalized end to end.
