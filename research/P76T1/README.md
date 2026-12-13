# A simultaneous T₁ obstruction for Chapter 3, Problem 16

Luis Noguera · Research checkpoint on main ae8cfbb296c04377bf6275540ccc7c7522c93c82

[Printed p. 20](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33) has P74 at Problem 14 and P76–78 at Problem 16, parts 1–3. The [draft](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=30) uses m73 and m75–77. The reuse review at 9070ad63272d89f0f93c16edac3d15b168296021 marks m75 as verified only for restricted scope.

## Theorem

For a target Z the following are equivalent.

1. Every T₁ Z-consonant space is consonant.
2. Every T₁ Z-harmonic space is consonant.
3. Z has a strict specialization pair, equivalently a Sierpiński subspace.

More strongly, given any set-indexed family of targets without strict pairs, **one** T₁ space X is harmonic for every listed target, yet is dissonant and fails both concordance and harmonicity for X × Sierpiński. The construction is hyperconnected and non-Hausdorff. Quantifiers in Lean use a common universe. Empty targets and empty families are allowed.

The forward obstruction in [P62–63](../../solved/P62-P63/) uses a point whose only open neighbourhood is the full space. That would violate T₁ in every nonsingleton example. The new step replaces this point by one chosen separately for each function. The distinction matters even for a family containing every target without strict pairs up to a fixed cardinal bound.

## Proof and dependencies

**P74 → dissonance.** Fix an infinite cardinal κ bounding the sizes of all power sets of listed targets, take D of size 2^κ, and give a copy K of D the cofinite topology. K is infinite compact T₁. In Lean it is a continuous image of the compact Boolean cube by the identity on underlying points. On X = K × D declare U open if for each (k,d) in U some open V containing k and B of size at most κ satisfy

    V × (D ∖ B) ⊆ U.

Crucially d may belong to B. These rectangles need not contain the original point. Unions use the witness from one member and intersections use P68.smallUnion. Every countable subset is closed by excluding its second projection. Thus X is T₁ and DissonantProjection.finiteCompact makes every compact subset finite. Projection to K is continuous, open (every allowed complement is nonempty), and onto. DissonantProjection.liftFull would give a compact subset projecting onto K under consonance, an impossibility. This checks both hypotheses that would be lost by simply using the ordinary product or a co-small topology alone.

**P68 → P74 evaluation.** Fix continuous f into a listed Z. For each open W meeting the image, its preimage contains a rectangle as above. The first coordinate excludes finitely many points. The second excludes at most κ. Pad inactive tests with empty exclusions. Twice applying P68.smallMany leaves a point c in all active preimages, since there are at most κ tests. Every neighbourhood of f(x) contains f(c). Absence of a strict pair gives the reverse implication. Hence for any fixed b in X

    ev⁻¹(W) = [{b}, W] × X.

This is open for compact-open on the function coordinate. The singleton observation is essential. The inequalities split_finest with isbell_splitting, is_finer_co and split_le_conjoining now force equality of all three topologies. The point c depends on f, but the observation b does not. The argument does not assume continuity of any selection of c.

**P77–78 → explicit failure.** If V is way below X in the open cover sense, it must be finite. Otherwise take distinct bₙ in V. The complements of the countable sets {bⱼ | j ≠ n} cover X and no finite selection covers V. Every nonempty open contains infinitely many points by the rectangle condition. Thus X fails corecompactness. DomainTest.concordanceCore and DomainTest.productConcordance applied to DomainTest.bitPair give failure at X × Sierpiński. Harmonicity there would include concordance. This completes the simultaneous statement.

**Return to P76.** A singleton index family proves necessity in both implications. For sufficiency apply FunctionCertificates.sierpinski_topology_detector to the strict pair and its distinguishing open. Harmonicity supplies the required compact-open and Isbell equality. This last direction is inherited.

## Scope and continuation

This is an exact classification with the universal quantifier over T₁ domains. P76 asks for conditions on the individual domain for fixed Z. That broader task remains open here. The example disproves T₁ sufficiency for every target lacking a strict pair. It does not disprove Hausdorff sufficiency. The common-rectangle argument cannot give Hausdorff examples because any two nonempty opens intersect. For a Hausdorff replacement, try retaining an open projection with no compact lift but requiring indistinguishability only for the given continuous maps. A target containing a path with distinguishable endpoints already detects completely regular domains by path_domain_detector.

[Dolecki and Mynard, When is the Isbell topology a group topology?, Props. 2.3–2.4](https://dolecki.perso.math.cnrs.fr/Isbellgroup0522.pdf) treat all-target consonance and real detection on completely regular domains. The present spaces are outside that latter class. No priority claim. P60 remains untouched since the equality proved here bypasses its general Isbell separation difficulty.

## Replay

Run bash research/P76T1/check.sh with Lean 4.19.0 and the pinned cached Mathlib. The script rebuilds the imports, checks warnings as errors and audits the six declarations in [Core.lean](Core.lean). [Audit](axioms.txt).

In a separate checkout of 16f177aeb6c95e46960547de080a3ec3c0bcb098 with pinned dependencies run

    node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/Probe.lean

[Trace](frontier.json) found Continuous.isOpen_preimage and Set.Finite.image. Both terms are replayed in invisible and bad respectively. The detector supplied these elementary steps only. The guide was read at 918ea41c3bdd776222d45243f987c54916a574c6.
