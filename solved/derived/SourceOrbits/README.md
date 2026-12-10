# Fixed-source orbit transfer (P1011(c), partial)

Exact branch source 33135138f18d61ea7d1ee36d3d4844c890b0c3d1, blob b05197f2fa7955e41632163549b62179dff69575. [CI 48441493142](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48441493142) succeeded; eleven printed audits, only standard axioms, no sorryAx.

For a compact Hausdorff topological inverse semigroup, fix an idempotent e and the slice of elements with source e. The target map on this slice is relatively open onto its image: the right action by the maximal group at e is transitive on every target fiber. The saturation of any relatively open set is relatively open by continuity of translations; the target map is a closed quotient by compactness. If the target orbit and the maximal groups are separable, the source slice is separable.

A countable set J of idempotents with each idempotent in the closure of J intersect its lower cone gives dense source slices, by right multiplication x e and continuity. Thus separable target orbits, separable groups and this lower-approximation hypothesis imply separability of S. This does not settle P1011(c): the lower approximation and orbit separability must be deduced from the original Lawson/separability hypotheses or bypassed. Hereditary separability requires a separate argument. The full pair projection is not assumed open.

Six new audited theorems: right_group_transport, same_fiber_transporter, source_orbit_relative_open, source_orbit_separable, dense_source_from_lower, separable_of_lower_source. Earlier countable-idempotent result is preserved in [InverseFiber](../InverseFiber/README.md).

## Lower-witness criterion: limits and positive case

[CI 48442546266](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48442546266) passed at commit 435b1b1a14b10659292c932c696b4c403e6464bb, source blob 9209c32326a19220e855835e59661e10d9421446. Four new audits are clean: atom_obstruction, binary_cube_no_lower_countable, compact_meet_min, countable_lower_of_local_compact.

A family of pairwise distinct points isolated within their own lower cones must be contained in every lower-dense set. The binary cube on any uncountable index set has such a family (unit vectors), so has no countable lower-dense set. For an index set of size continuum the cube is a separable compact Lawson semilattice: countable finite-coordinate Boolean cylinder functions on the Cantor index set realize every finite pattern. This latter separability/Lawson argument is mathematical, not yet formalized in this module. The compact split interval with minimum operation also gives a written hereditary-separable obstruction (see RESEARCH_HANDOFF.md). These refute the proposed auxiliary implication, not P1011(c).

Conversely, a compact nonempty meet-closed set with closed principal lower cones has a minimum. In a second-countable space, if every open neighborhood contains a compact meet-closed neighborhood, a countable lower-dense set follows by extracting countable local covers and collecting minima. Compact Hausdorff second-countable Lawson semilattices have the needed local witnesses by regularity and continuity of meet. Full formal integration with the inverse-semigroup theorem remains pending. No general P1011 solution claimed.

## Exact translation-image compression (verified)

[CI 48442721846](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48442721846) succeeded, source commit 4038ba43ab37612b7e11887a014306d515fa20f7, blob 16b4463338a704c503bd0afe782bd994f9117658, seventeen printed audits (standard axioms only). For a countable set J whose closure contains the source idempotents, S is the closure of the union of the images S d for d in J. Proof: multiplication sends source(x) to x under e↦xe. Separability of S is equivalent to separability of every S d in this countable family. This avoids the failed lower-density hypothesis completely. If d is idempotent, S d is a principal left ideal, the image of right multiplication. No proof that all such ideals are separable from the original assumptions yet. No hereditary conclusion asserted. The Lean names are dense_right_ideals (historical name for right-translation images, not algebraic right ideals) and separable_iff_translation_images.

## Compact second-countable Lawson model (verified)

[CI 48444425452](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48444425452), commit 4cf6ee500d4c87a41e9cad932475b2f0290f3c7b, exact source blob 5a27950fd61fd75517a9dfcff7eff0cd52cdb824. Seven additional audits, standard axioms only. The local meet-neighborhood bridge is now verified: continuity preserves meet-closedness under closure, principal lower cones are closed, and compact second-countable Lawson semilattices admit countable lower witnesses. Every subset of a second-countable model is relatively separable. Continuous meet-compatible model i:E→S containing every source idempotent, fixed by inversion, transfers lower witnesses and separability of target orbits. The integrated separable_of_lawson_model proves separability of S under compact Hausdorff second-countable Lawson model and separable maximal groups; no separately assumed orbit separability or lower witnesses. To instantiate with the actual Idem subtype still requires explicit algebra/typeclass crosswalk. This is the metrizable-idempotent special case, not P1011(c) for all separable Lawson semilattices or the hereditary conclusion.

## Actual idempotent subtype (verified)

CI [48445401606](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48445401606), commit 911b64b2e4487cbe7639b2c5288e1fd133952a5c, blob ad65e1384fd644b407cbad862b24695b5229c121. The concrete commuting-idempotent semilattice, inversion fixedness, closed subtype compactness and separable_of_lawson_idem are verified. The abstract model is no longer an additional premise: second countability of the actual idempotent space, Lawson local basis, separable maximal groups and compact Hausdorff inverse semigroup suffice. General separable Lawson and hereditary cases remain unresolved here. No priority claim.

## Relative cellularity transfer (P1011(b), verified partial case)

[CI 48486752298](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48486752298) SUCCESS, job 148947432131; branch eb99f2ef03b0d43cc46fde27dba66436c1aa764a, blob 3702779ac0251765447deb468cc9c2ccd4bd2c79 archived verbatim on main 0c8c9c2cc2119dc38c9091664e8074f60ca6513a. Six standard-axiom audits: relCCC_dense_traces, fiber_relCCC, source_orbit_relCCC, relCCC_of_lower_source, relCCC_of_lawson_model, P1011b_lawson. A countable dense union of relative CCC traces is CCC. This and the previously verified fixed-source relative openness remove the need for separable groups in the compact second-countable Lawson model. Compact maximal groups have CCC by Haar measure (external input). The original P1011(b) does not assume Lawson, so this is a partial result. Compact metrizable non-Lawson semilattices exist; see Banakh, Bardyla and Gutik, The Lawson number of a semitopological semilattice, 2021, Example 1 (https://doi.org/10.1007/s00233-021-10184-z). Do not infer Lawson from second countability.

## Matrix-unit cube counterexample

[Full proof and verification](../../P1011/README.md). P1011(a) and ordinary P1011(c): verified negative ZFC answers by the concrete compact inverse semigroup of five-element matrix units with singleton-supported off-diagonal elements. [CI 48490684882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882) SUCCESS, 17 standard-axiom audits, exact main archive 3c91ba487751d95c311dcf7d6365f1328d3f7e5e. Both CCC and separability of C fail to transfer to S, even with all maximal groups trivial and E separable Lawson. The hereditary (c) and general (b) remain unresolved here; (d) is addressed in the subsequent six-class counterexample. Priority independently unverified. The concrete namespace MatrixUnitCube extends the archived source. The example explains why the earlier separable-Lawson lower-density route cannot yield general separability of S. The second-countable Lawson positive case remains valid.


## Partial-permutation cube (P1011(d))

See [P1011(d) audit](../../P1011/README.md#p1011d--successful-formal-audit-2026-12-10). Exact source now f2e13c4654927cb048d839bde9fa16cf2deb8bc0 at CI 48587755082; includes endpoint embedding, countable-coordinate compression and six-class written counterexample. External class bridges remain written.


## General sigma-product compression — verified

CI [48588698830](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48588698830), job 149302248124, commit fa834ed36ad615b9be2c4c62bcf0cae50a7444b7, exact blob ed8ec85ae60c5c7d539f887f346be3f10b5e0444. All three new audits standard axioms only: sigma_countable_factor, sigma_separable_fragments, sigma_separable_secondCountable. A continuous injective countably-supported real coordinate map on a separable space factors injectively through countably many coordinates; on compact X this gives second countability. Classical separable Corson compression, no novelty claim.


## Jump-group construction: generic core verified

CI [48591897646](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48591897646), job 149313793065, commit 4ff156837f881dbf852992e5744046afa166e1cc, exact blob c4e1b7815ddb150de61251e3d30b36106053cef7. All thirteen JumpGroups axiom prints standard, no sorryAx. Verified: allowed_mul, data, inverse_unique, shape, closed_space, compact_space, mark_open, idem_base, base_idem, fiber_two, base_cont, base_mul_cont, not_relSep. The actual split interval instantiation and integrated hereditary hypotheses are not yet certified. Original book Q1011 and Banakh–Bokalo 2003 Problem 10(c) have been checked; the latter says positive for Clifford semigroups, citing Banakh 2003 DOI 10.1016/S0166-8641(02)00083-4. Full text of that cited article not retrieved; abstract alone cannot reconcile the apparent conflict. The 2007 chapter does not repeat the Clifford-positive assertion. See research/P1011c-jump-groups.md. No new priority or full numbered closure asserted.
