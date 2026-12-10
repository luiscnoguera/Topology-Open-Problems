# Fixed-source orbit transfer (P1011(c), partial)

Exact branch source 33135138f18d61ea7d1ee36d3d4844c890b0c3d1, blob b05197f2fa7955e41632163549b62179dff69575. [CI 48441493142](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48441493142) succeeded; eleven printed audits, only standard axioms, no sorryAx.

For a compact Hausdorff topological inverse semigroup, fix an idempotent e and the slice of elements with source e. The target map on this slice is relatively open onto its image: the right action by the maximal group at e is transitive on every target fiber. The saturation of any relatively open set is relatively open by continuity of translations; the target map is a closed quotient by compactness. If the target orbit and the maximal groups are separable, the source slice is separable.

A countable set J of idempotents with each idempotent in the closure of J intersect its lower cone gives dense source slices, by right multiplication x e and continuity. Thus separable target orbits, separable groups and this lower-approximation hypothesis imply separability of S. This does not settle P1011(c): the lower approximation and orbit separability must be deduced from the original Lawson/separability hypotheses or bypassed. Hereditary separability requires a separate argument. The full pair projection is not assumed open.

Six new audited theorems: right_group_transport, same_fiber_transporter, source_orbit_relative_open, source_orbit_separable, dense_source_from_lower, separable_of_lower_source. Earlier countable-idempotent result is preserved in [InverseFiber](../InverseFiber/README.md).
