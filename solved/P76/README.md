# P76 — Sufficient domain conditions for detecting consonance

**Visual proof**

- [m75 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/44b026ba30af4d3ece649f6e033cb5f0367049f6/media/proof-series/m75-visual-proof.mp4)

Luis Noguera · *Open Problems in Topology II*, Chapter 3, Problem 16(1), printed p. 20, [draft marginal m75](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=30).

**Book question.** For a fixed target \(Z\), under what condition on the domain \(Y\) does \(Z\)-consonance imply consonance?

## Fixed-target answer

If \(Y\) has a clopen basis and \(Z\) is nonindiscrete, then \(Z\)-consonance implies consonance, and the converse also holds. More generally, for completely regular domains one can instead assume the target admits a path with topologically distinguishable endpoints.

- [Clopen-basis proof](../derived/RelationalCertificates/P76Clopen.md) · [`clopen_domain_detector`](../derived/RelationalCertificates/RelationalCertificates.lean#L8918)
- [Path proof](../derived/RelationalCertificates/P76ScalarMasks.md) · [`path_domain_detector`](../derived/RelationalCertificates/RelationalCertificates.lean#L9404)

## Sequential-mask answer

For every fixed target \(Z\), the implication also holds if:

1. A subset of \(Y\) is clopen whenever its restriction to each compact agrees with a global clopen. This holds in every k-space.
2. The product of the Scott space of opens of \(Y\) and the compact-open space \(C_k(Y,2)\) of clopen masks is sequential. Here 2 is discrete.
3. For every compact \(A\subseteq Y\), the intersection of all clopens containing \(A\), with its original subspace topology, is consonant.

In fact these three conditions imply consonance without using \(Z\)-consonance. Compact-open convergence makes a sequence of masks eventually equal to its limit on each compact. The intersections of the limit with the successive tails are therefore clopen and increase to the limit. This gives sequential closedness of the bad pairs for each Scott test. Hypothesis 2 turns it into closedness, allowing the compact anchor and Scott neighborhood to be chosen together. Hypothesis 3 recovers a compact generator for the original test.

[Written proof and further variants](https://github.com/luiscnoguera/Topology-Open-Problems/blob/3311c4df36109d559af89018bf42c25ae38443c1/research/P76MetricPaths/MaskConvergence.md) · [`sequential_consonant`](MaskConvergence.lean#L355) · [Successful Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49083346831), commit `091c8fd6bc1e63388e3fa119331e28ae7f1866a5`. Replay with `bash solved/P76/check.sh` from a checkout with the pinned Mathlib cache. The written compact-parameter variant is not included in this certificate.

These provide sufficient conditions answering the stated question. They are not claimed to classify every individual domain–target pair, nor to establish bibliographic priority.
