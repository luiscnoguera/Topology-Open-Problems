# P76 and P74: exact target classification on metrizable and Tychonoff domains

Luis Noguera · Written proof, pending Lean replay and independent review.

Base: c4385b00ce2319cf9ee51361e2eec5deb245b967 (one commit ahead of the requested minimum).
Printed Chapter 3, Problem 16(1), p. 20 ([printed page](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33)); related Problem 14. Draft marginal m75, not printed P75.

## Theorem

For an arbitrary topological target Z, the following five conditions are equivalent:
1. Every metrizable Z-consonant space is consonant.
2. Every Tychonoff Z-consonant space is consonant.
3. Every metrizable Z-harmonic space is consonant.
4. Every Tychonoff Z-harmonic space is consonant.
5. There is a continuous path [0,1] → Z whose endpoints are topologically distinguishable (some open contains exactly one).

The same witness works for every failing target at once, with no cardinal bound. This is a complete universal classification on these two classes, not a solution of the full fixed-target individual-domain question P76. No new numbered closure.

## Reuse chain

* [path_domain_detector](../../solved/derived/RelationalCertificates/RelationalCertificates.lean) (see [scalar masks](../../solved/derived/RelationalCertificates/P76ScalarMasks.md)) → a distinguishing path detects consonance on every completely regular space → all required regularity is present → prove necessity using a path-connected dissonant metrizable domain.
* [consonant_open_embedding](../../solved/derived/RelationalCertificates/RelationalCertificates.lean) from P62–63/P74 → an open subspace of a consonant space is consonant → construct an open region with a dissonant retract.
* [generic_harmonic](../../solved/P74/Transfer.lean) → singleton evaluation with open-membership equality → replace the generic point by a fixed point connected by paths to all other points, without requiring equality of target values.

## Proof

Let Q be the rational line with its ordinary topology. Its dissonance is a published input, e.g. Costantini and Watson, On the dissonance of some metrizable spaces, Topology Appl. 84 (1998), 259–268 ([publisher](https://www.sciencedirect.com/science/article/pii/S0166864197000965)). This is the same input used in the prior clopen-domain result. The new construction does not assume a new dissonance theorem.

Put X = (Q × R) ∪ (R × {0}), as a subspace of R². It is separable metrizable and hence Tychonoff. Each point (x,y) can be joined to (0,0) by the two straight segments (tx,0) and (x,ty), 0≤t≤1. Indeed, when y≠0, x is rational; if y=0 the second segment stays on the horizontal axis.

The open subspace A = X ∩ {y>0} is homeomorphic to Q × (0,∞). Projection onto Q has a continuous section q↦(q,1).

**Retract lemma.** If s:B→A and r:A→B are continuous with r∘s=id, consonance of A implies consonance of B. For a compact family H of opens in B define L={V open in A : s⁻¹(V)∈H}. Inverse images preserve unions and inclusions, so L is compact: from a cover with union in L, apply the finite union condition of H to the inverse images and lift finitely many chosen preimages to their original opens. For U∈H, r⁻¹(U)∈L. Consonance gives compact K⊆r⁻¹(U) generating L there. Its continuous image r[K] is compact and lies in U. If O is open containing r[K], then r⁻¹(O) contains K, hence belongs to L. Therefore O=s⁻¹(r⁻¹(O))∈H. This proves the lemma.

By the archived open-embedding theorem, consonance of X would imply consonance of A, then the retract lemma would imply consonance of Q. Contradiction. This preserves the actual obstruction in an open subspace while changing the global connectivity.

Suppose Z has no path with distinguishable endpoints. For any continuous f:X→Z, any x∈X, and any open W⊆Z, compose f with the two segments above. Since their endpoints cannot be distinguished, f(x)∈W iff f(b)∈W, where b=(0,0). This is open-membership equivalence, not necessarily equality of values (Z need not be T0). Therefore for the compact-open topology k,
ev⁻¹(W) = [{b},W] × X.
The right side is open because a singleton is compact. Hence evaluation is jointly continuous for k. As in P74, testing the greatest splitting topology against this very evaluation proves σ⊆k; the archived inequalities k⊆I⊆σ prove all three equal. Consequently X is Z-harmonic (hence Z-consonant) but dissonant. Empty targets also satisfy the statement since C(X,Z) is empty.

Conversely, if a distinguishing path exists, reverse it if necessary and compose with the continuous clamp R→[0,1], obtaining a continuous gamma:R→Z with gamma(1) in some open W and gamma(0) outside W. The existing path_domain_detector proves k=I iff consonance for every completely regular domain. Harmonicity implies k=I. This proves all five equivalences, including necessity for both domain classes and for both antecedents.

## Adversarial checks and limits

* An embedding of Q as an arbitrary subspace is not enough: consonance is not assumed hereditary to arbitrary subspaces. The proof uses an open subspace and an actual retraction, with continuity checked.
* Path connectedness alone does not force maps into all Hausdorff targets to be constant. The exact target hypothesis excludes distinguishing paths. In particular R is on the positive side. Discrete two-point targets, the Cantor space and the rationals are on the negative side.
* Merely connected targets can be path-disconnected. No inference from connectedness alone is used. Strict specialization pairs admit a distinguishing path (a two-valued step map with open high-value preimage).
* This is not a classification for all Hausdorff domains; those need not be completely regular. For fixed target without a distinguishing path, individual non-path-connected domains can still detect consonance, e.g. a clopen-base domain and a nonindiscrete target. The unrestricted P76 pair classification remains open.
* Related P74 is already recorded as solved at unrestricted-domain scope; this restricted universal classification is a refinement, not another numbered solution.
* Literature check: Dolecki–Mynard, When is the Isbell topology a group topology?, Prop. 2.4 ([arXiv](https://arxiv.org/abs/1002.2886)), covers the real target and completely regular domain. Costantini–Watson establishes Q dissonance. No claim of historical priority for the new combination.

## Verification status

The written argument is complete relative to the published Q dissonance theorem. The Lean source is a candidate, not a compiled certificate. The current execution container has Node but neither Lean nor Lake; git ls-remote failed DNS resolution for github.com. The GitHub connector does permit branch writes. No detector run, no search result and no new axiom audit is claimed. See the probe and replay instructions in this directory. The existing imported theorems retain their previous audit status.

## Individual-domain consequence

For every nonempty path-connected completely regular domain Y, the implication in P76 holds exactly when Y is consonant or Z admits a distinguishing path. This follows in both directions without the rational-line input: if Z admits such a path use path_domain_detector; otherwise the singleton-evaluation argument applies to Y itself, so Y is always Z-harmonic and the implication is equivalent to consonance of Y. The same equivalence applies to P74's implication on this family. In particular if Y is a path-connected metrizable dissonant space, its detecting targets are exactly those described above. The empty domain is consonant, so the equivalence extends to it. This is an exact fixed-pair classification on a new domain family; outside complete regularity and path connectedness the general P76 question remains.

## Reproduction commands

In the configured research checkout, run:

    bash research/P76MetricPaths/check.sh

In a separate checkout of detector commit 16f177aeb6c95e46960547de080a3ec3c0bcb098, with its pinned Mathlib cache:

    node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/research/P76MetricPaths/Probe.lean

The probe tests compact image transport in the retract argument. The handwritten candidate uses IsCompact.image; it is not a detector-discovered term. The commands are provided for reproduction, not reported as executed.
