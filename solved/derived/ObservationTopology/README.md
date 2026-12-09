# Observation topology — exact reconstruction by relational tests

This is a formal reconstruction of the classical topological basis and Kuratowski closure axioms, not a claim of novelty or an algorithm deciding arbitrary topology problems.

Take a set X and a family T of subsets, interpreted as tests/observations. Define C_T(A)={x: for every U∈T with x∈U, there is y∈U∩A}. For any family T the operator is extensive, monotone and idempotent. It preserves the empty set exactly when T covers X. It preserves binary unions exactly when T satisfies local meet: whenever x∈U∩V for U,V∈T, some W∈T contains x and lies inside U∩V.

Necessity of local meet: x does not belong to either C_T(X\U) or C_T(X\V). By the union law it is not in C_T((X\U)∪(X\V)). A test witnessing this failure contains x and lies inside U∩V. Sufficiency follows by refining any pair of tests witnessing failure of membership in C_T(A) and C_T(B). Idempotence uses the very same test at the intermediate witness.

Under coverage and local meet define open O by the condition that each x∈O has a test U⊆O containing it. Lean verifies the topology axioms directly, proves that the resulting ordinary closure is C_T, and proves that taking all open subsets as tests recovers the original topological space structure exactly. This is a lossless representation; arbitrary restriction of tests need not preserve the original topology.

Application: P20 obtains a countable network by finite local test compression; convex hull recovers a base. P1012 has a different operator, restricting compact witnesses before applying ordinary closure; it need not be idempotent. P34/P35 use existential saturation under cover relations rather than this universal/existential observation closure. Keeping the quantifier patterns explicit avoids treating distinct operators as equal.

[Lean source](ObservationTopology.lean) · [CI 48422614319](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48422614319) at a8874bfdd9d656479f2848f2a28c00b73dba4daf. Six printed audits: empty_iff_cover, union_iff_localMeet, idempotent, closure_realize, exact_reconstruction, topology_reconstruction. Only propext, Classical.choice, Quot.sound; no sorryAx.


## Morphisms, compactness, and a necessary limit of the abstraction

The extended module at c87e305f6486397515b761eeec8b263d53267f31 verifies two additional exact equivalences. Continuity between realized observation spaces is equivalent to local lifting of every target test V containing f(x): there is a source test U containing x with f(U)⊆V. A set K is compact iff every assignment of a test V_x containing x to each x∈K has a finite subfamily covering K. The forward direction is compactness; the reverse refines an arbitrary open cover pointwise by tests and lifts the finite test selection back to the original open cover.

The last theorem, single_witness_closure_forces_all_closed, proves that if ordinary closure of every set A in a T1 space is expressible as {x:∃y∈A, R(x,y)} for one fixed relation R, then every subset is closed. Indeed, a witness y gives x∈closure({y})={y}, so x∈A. Thus such an existential saturation represents ordinary closure in a T1 space only when the space is discrete. It is necessary to retain the universal neighborhood quantifier in our common framework. This formally excludes a tempting but invalid generalization of the star calculus.

[Integrated CI 48422870600](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48422870600): nine printed audits, only the standard Lean axioms, no sorryAx. The earlier experimental qualification is superseded. These are classical mechanisms formalized as infrastructure, not new resolutions of numbered problems.
