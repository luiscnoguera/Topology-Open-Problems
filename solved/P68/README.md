# P68 · No universal target detects concordance

**Visual proof**

- [m67 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/44b026ba30af4d3ece649f6e033cb5f0367049f6/media/proof-series/m67-visual-proof.mp4)

Luis Noguera · Topology Open Problems

**Answer to Chapter 3, Problem 10: negative in ZFC.** See Georgiou, Iliadis and Mynard, [draft p. 19, marginal 67](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=29) and [printed p. 19, marginal 68](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=32). The quantifier ranges over arbitrary domains. The example below is T₁ and non-Hausdorff. No historical priority claim is made.

**Reuse chain.** [P65–P67](../P65-P67/README.md) and [P74](https://github.com/luiscnoguera/Topology-Open-Problems/blob/214f3edf3f3bb9aebfc8d83b14ae3453b45eca3b/research/bridge-reuse/P74HarmonicTransfer.lean) → evaluation of a jointly continuous family along a continuously chosen argument, the splitting/Isbell/compact-open inequalities, and the target-retract lemma → the problem permits choosing both a domain depending on the proposed target and a second target → force coincidence for all small targets while retaining a diagonal failure for the domain itself → refute universal detection. The [earlier generic-point argument](../derived/RelationalCertificates/P68GenericPoint.md) excluded T₁ targets only. Here the proposed target has no separation requirement.

## The stronger statement

For any set-indexed family of spaces Zᵢ, there is one space X such that

* on every C(X,Zᵢ) the compact-open, Isbell and greatest splitting topologies coincide,
* on C(X,X) the greatest splitting topology is strictly finer than Isbell.

In particular, for every Z there exists a Z-harmonic domain that fails concordance. This also rules out an unrestricted single-target test for harmonicity. It does not classify the restricted domains requested in Problem 16(3).

Write k, I, σ for the three topologies, ordered here by inclusion of opens. We reuse k ⊆ I ⊆ σ from the project. A set U is σ-open exactly when every jointly continuous family F:P × X → Z has open parameter preimage {p : F(p,–) ∈ U}. For I use subbasic tests [H,W] consisting of the functions whose preimage of W belongs to H, where W is open and H is an upward closed family of opens with the finite subunion property.

Take an infinite cardinal κ bounding the cardinalities of all the power sets of the targets. Take |X| > κ and declare the open sets to be the empty set and all sets with complement of cardinality at most κ. Call such complements small. Finite unions of small sets are small, so this defines a topology. Points are closed and any two nonempty opens intersect. Lean takes the power set of a set of size κ as X.

## 1. Coincidence for a small target

Fix Z with |𝒫(Z)| ≤ κ. Suppose U is σ-open and f ∈ U has no compact-open neighborhood contained in U. For every finite set t of pairs (x,W) in X × 𝒫(Z), choose gₜ outside U passing all relevant tests in t. A test requires gₜ(x) ∈ W whenever W is open and f(x) ∈ W. These choices exist since each relevant test is compact-open on the singleton {x}.

For each W hit by f choose an anchor a(W) with f(a(W)) ∈ W. For each t let Eₜ be the union of the complements of all **nonempty** preimages of open sets under gₜ. This union has size at most κ. There are at most κ opens and each contributes at most κ points.

Build S ⊆ X × 𝒫(Z) of size at most κ containing all anchor pairs (a(W),W) and satisfying

    t finite and contained in S  ⇒  Eₜ × 𝒫(Z) ⊆ S.

Start with the anchors and add the prescribed sets for every finite subset of the current stage, repeating ω times. The size bound persists because κ is infinite. Each finite subset of the union appears at a finite stage. This is smallHull in Lean.

On the parameter set C(X,Z) isolate all points except f. A set containing f is open if it contains every gᵣ with t ⊆ r ⊆ S and r finite, for some finite t ⊆ S. Finite unions of thresholds prove the intersection axiom, even when selected maps repeat.

**The evaluation family on this parameter space is jointly continuous.** Only (f,x) needs checking. Let W be open with f(x) ∈ W. Use c = x if (x,W) ∈ S, and c = a(W) otherwise. The set

    L = f⁻¹(W) ∩ ((X ∖ {y : (y,W) ∈ S}) ∪ {c})

is an open neighborhood of x. For every finite r ⊆ S containing (c,W), gᵣ(c) ∈ W. Thus gᵣ hits W. Any y with gᵣ(y) outside W belongs to Eᵣ and has (y,W) ∈ S. Consequently gᵣ maps L into W. All maps taking L into W therefore form a parameter neighborhood of f, as required.

Splitting now makes U open for this parameter topology, impossible since every threshold t already admits r = t with gₜ outside U. Thus σ ⊆ k. The P74 chain closes both equalities immediately. The argument uses only open preimages in Z, never equality of values inferred from indistinguishability. It also works vacuously when C(X,Z) is empty.

## 2. A finite deletion lemma for Isbell tests

If W ∈ H for a compact family H, then W ∖ {i} ∈ H for all but finitely many i. Otherwise choose countably many distinct exceptions bₙ, necessarily in W. Put D = {bₙ}. The opens (W ∖ D) ∪ {bₙ} cover W. A finite subunion belongs to H and omits some bₙ. Upward closure then puts W ∖ {bₙ} in H, a contradiction. This includes the empty finite subunion case. Countability of D is enough since κ is infinite.

## 3. Failure at the self-target

Fix distinct a,b ∈ X. The set

    U = {g ∈ C(X,X) : g(g(a)) ≠ b}

contains the identity and is σ-open. This is the diagonal mechanism from the Escardó–Lawson–Simpson witness used in P65–P67, with the moving argument reduced to one evaluation. For every joint F, the map p ↦ (p,F(p,a)) is continuous. Its composition with F is continuous and X ∖ {b} is open.

For i ≠ a define gᵢ by sending a to i, i to b and fixing all other points. This is continuous since the preimage of a nonempty open misses at most its original complement and two extra points. Every gᵢ lies outside U.

For any Isbell subbasic neighborhood [H,W] of the identity we have W ∈ H. If W is empty the test accepts every map. Otherwise, outside a small set of indices, i belongs to W and W ∖ {i} belongs to H by §2. For each such i the preimage gᵢ⁻¹(W) contains W ∖ {i}, so gᵢ passes the test. A finite intersection still excludes at most κ indices. Choose i outside them and distinct from a. Thus every Isbell neighborhood of the identity meets the complement of U. This proves strictness.

The same X also fails B-concordance whenever X is a retract of B by the P65–P67 theorem nonconcordance_extension. The direct choice B = X suffices for the original question.

## 4. Verification and scope

Research source: [9070ad6](https://github.com/luiscnoguera/Topology-Open-Problems/commit/9070ad63272d89f0f93c16edac3d15b168296021). The proof file was recompiled independently against the main archive of RelationalCertificates (Lean 4.19.0; pinned Mathlib; warnings as errors). Only standard axioms occur.

[Detector.lean](Detector.lean) imports the existing RelationalCertificates module. The final theorem P68_negative has no mathematical premises. The stronger familyCounterexample, retractObstruction and noUniversalHarmonicDetector are checked separately. The Lean definition of splitting tests parameters in the same universe. The upper proof needs only the particular parameter C(X,Z), in that universe. The diagonal proof works for parameters in every universe by the same composition. Thus the written proof also gives the unrestricted statement directly.

From the repository root with Lean 4.19.0 and the Mathlib revision checked by the script, run

    bash solved/P68/check.sh

The script recompiles the dependency, checks the integrated file with warnings as errors, rejects sorryAx and audits the [eleven axiom lists](axioms.txt). The [search probe](Probe.lean) is separate. To repeat it with the original detector in a fresh worktree run

    git worktree add --detach ../det68 16f177aeb6c95e46960547de080a3ec3c0bcb098
    node ../det68/research/BridgeProIntake.mjs --frontier-report solved/P68/Probe.lean

[Search output](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P68/frontier.json) returned Continuous.comp hF hpair in five attempts. The standalone proof twice replays the term. The diagonal theorem supplies the pair continuity from joint continuity. Search did not supply the small hull, deletion argument or counterexample.
