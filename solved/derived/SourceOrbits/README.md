# Fixed-source orbit transfer (P1011(c), partial)

Exact branch source 33135138f18d61ea7d1ee36d3d4844c890b0c3d1, blob b05197f2fa7955e41632163549b62179dff69575. [CI 48441493142](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48441493142) succeeded; eleven printed audits, only standard axioms, no sorryAx.

For a compact Hausdorff topological inverse semigroup, fix an idempotent e and the slice of elements with source e. The target map on this slice is relatively open onto its image: the right action by the maximal group at e is transitive on every target fiber. The saturation of any relatively open set is relatively open by continuity of translations; the target map is a closed quotient by compactness. If the target orbit and the maximal groups are separable, the source slice is separable.

A countable set J of idempotents with each idempotent in the closure of J intersect its lower cone gives dense source slices, by right multiplication x e and continuity. Thus separable target orbits, separable groups and this lower-approximation hypothesis imply separability of S. This does not settle P1011(c): the lower approximation and orbit separability must be deduced from the original Lawson/separability hypotheses or bypassed. Hereditary separability requires a separate argument. The full pair projection is not assumed open.

Six new audited theorems: right_group_transport, same_fiber_transporter, source_orbit_relative_open, source_orbit_separable, dense_source_from_lower, separable_of_lower_source. Earlier countable-idempotent result is preserved in [InverseFiber](../InverseFiber/README.md).

## Lower-witness criterion: limits and positive case

[CI 48442546266](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48442546266) passed at commit 435b1b1a14b10659292c932c696b4c403e6464bb, source blob 9209c32326a19220e855835e59661e10d9421446. Four new audits are clean: atom_obstruction, binary_cube_no_lower_countable, compact_meet_min, countable_lower_of_local_compact.

A family of pairwise distinct points isolated within their own lower cones must be contained in every lower-dense set. The binary cube on any uncountable index set has such a family (unit vectors), so has no countable lower-dense set. For an index set of size continuum the cube is a separable compact Lawson semilattice: countable finite-coordinate Boolean cylinder functions on the Cantor index set realize every finite pattern. This latter separability/Lawson argument is mathematical, not yet formalized in this module. The compact split interval with minimum operation also gives a written hereditary-separable obstruction (see RESEARCH_HANDOFF.md). These refute the proposed auxiliary implication, not P1011(c).

Conversely, a compact nonempty meet-closed set with closed principal lower cones has a minimum. In a second-countable space, if every open neighborhood contains a compact meet-closed neighborhood, a countable lower-dense set follows by extracting countable local covers and collecting minima. Compact Hausdorff second-countable Lawson semilattices have the needed local witnesses by regularity and continuity of meet. Full formal integration with the inverse-semigroup theorem remains pending. No general P1011 solution claimed.
