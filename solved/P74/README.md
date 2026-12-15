# P74 · When does Z-harmonicity imply consonance?

**Visual proof**

- [m73 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/44b026ba30af4d3ece649f6e033cb5f0367049f6/media/proof-series/m73-visual-proof.mp4)

Luis Noguera · Chapter 3, Problem 14 · [printed p. 20, P74](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33) · [draft p. 20, m73](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=30)

**Answer.** The exact condition on Z guaranteeing the implication for every space Y is that Z contain a Sierpiński subspace. Equivalently, there exist p and q such that every open containing q contains p, while some open contains p and omits q. Call this a strict specialization pair.

This gives a sharp target condition for the open-ended question. For individual domains the condition need not be necessary. For example, a consonant domain satisfies the implication for every target. We also obtain a precise two-variable result when Y has a point b whose only open neighborhood is Y. In that case

    (Y is Z-harmonic ⇒ Y is consonant)
        ⇔ (Y is consonant or Z contains a strict specialization pair).

There is a **single nonconsonant domain** of this kind that is Z-harmonic exactly for targets without a strict pair. Consequently the classification does not require a different domain for each failing target. This witness has no T₁ separation requirement. The universal equivalence does not assert necessity on the smaller class of completely regular domains.

## Proof and use of earlier solutions

Write k, I and σ for the compact-open, Isbell and greatest splitting topologies on C(Y,Z), ordered by inclusion of opens. Z-harmonicity is k = I = σ. A compact family H of opens is upward closed among opens and whenever a union belongs to H, some finite subunion belongs to H. Consonance means that for each U in H there is a compact A contained in U such that all its open supersets belong to H.

**Reuse chain.** [P62–P63](../P62-P63/README.md) → the indicator theorem sierpinski_topology_detector → Z-harmonicity supplies k = I → consonance whenever the target has a strict pair. The converse uses the same open embedding and the splitting bounds used in [P68](../P68/README.md). The remaining obligation in the [earlier P74 transfer](https://github.com/luiscnoguera/Topology-Open-Problems/blob/9070ad63272d89f0f93c16edac3d15b168296021/research/bridge-reuse/P74HarmonicTransfer.lean) was a nonconsonant space. We construct one below and discharge the premise in Lean.

### 1. An open projection that has no compact lift

Suppose π from X onto a compact T₁ space K is open and continuous. If X is consonant, some compact A in X maps onto K. Indeed let H consist of the open sets meeting every fiber. It is a compact family since the open images of any family whose union belongs to H cover K, hence finitely many suffice. Apply consonance at X. If the resulting A missed a fiber over k, the inverse image of K minus {k} would be an open superset of A outside H. This proves the lift assertion.

Take K to be Cantor space and D the underlying set of the reals. On X = K × D declare U open when, for each (k,d) in U, there is an open neighborhood V of k and a countable B in D such that

    V × (D ∖ B) ⊆ U.

The rectangle need not contain the original point. Arbitrary unions satisfy the rule directly. For intersections intersect the two neighborhoods and unite the two countable exceptions. The projection to K is continuous by taking B empty. It is open since D minus any countable B is nonempty, so every point in the projection has a neighborhood inside it. It is onto.

Every countable C in X is closed. Use V = K and remove the second projection of C. Thus every compact subset is finite. Otherwise it would contain a countably infinite closed discrete subset, impossible in a compact space. In Lean the cover consists of the complements of that sequence with one term restored in each open. No finite subset projects onto the infinite K. The lift assertion therefore proves X nonconsonant. This construction avoids an external dissonance assumption about the rationals.

### 2. The same domain for every failing target

Use the P62–P63 extension Y = X ∪ {b}, whose opens are those of X and Y itself. X is open in Y. Open heredity of consonance, proved by consonant_open_embedding, makes Y nonconsonant.

Suppose Z has no strict pair. For any continuous f from Y to Z and any open W in Z, if f(b) belongs to W then every f(y) belongs to W. The converse holds since a failure would give the strict pair f(y), f(b). This uses open membership only and allows topologically indistinguishable values.

The inverse image of W under evaluation is therefore exactly

    {f : f(b) ∈ W} × Y.

This is open for k times the topology of Y, since {b} is compact. Evaluation is jointly continuous for k. Testing a splitting topology against this very evaluation gives σ ⊆ k. The existing k ⊆ I ⊆ σ chain proves Z-harmonicity. The argument works for any Y with such a b and also handles the empty target.

### 3. Positive implication and sharpness

For a strict pair p,q and an open U in Y, the map taking p on U and q elsewhere is continuous. P62–P63 already proved that compression of the Isbell tests for these indicators into finite compact-open tests yields a compact generator for every compact family at U. Applying that theorem to k = I proves consonance. Combined with §2 this proves both displayed conditions and the single-domain assertion.

## Formal evidence

* [Witness.lean](Witness.lean) proves the lift theorem and constructs the dissonant space.
* [Transfer.lean](Transfer.lean) retains the previously checked generic extension transfer verbatim.
* [Classification.lean](Classification.lean) proves P74.classification, P74.anchored and P74.singleTest. P74.consonanceDetectors also instantiates the earlier P62–P63 theorem without a witness premise.
* [Axiom output](axioms.txt) covers thirteen declarations. Run `bash solved/P74/check.sh` from the configured repository root with Lean 4.19.0 and the Mathlib commit checked by the script. It recompiles the archived dependency and the proof modules with warnings as errors. The quantified Lean statements use a common arbitrary universe. The written proof handles unrestricted parameter spaces because joint evaluation bounds every splitting topology and Isbell is splitting for arbitrary parameters.

The [detector probe](Probe.lean) was run from an independent worktree pinned to 16f177aeb6c95e46960547de080a3ec3c0bcb098 with `node ../det/research/BridgeProIntake.mjs --frontier-report solved/P74/Probe.lean`. The [report](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P74/frontier.json) records a countable-image term in four attempts, replayed in smallExclusions. The other goal exhausted the search budget. The auxiliary missingFiber proof uses closedness of finite sets in T₁ spaces. The main proof needs only finiteness of the image. The search file is separate from the proof build.

The result here concerns the stated implication. It does not count the second proof of the P62–P63 classification as another problem or claim priority over the literature.
