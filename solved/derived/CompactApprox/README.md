# P1012 — compact approximation as a closure operator

The Lviv chapter asks for a countably compact weak AC-space that is not AC. We do not construct such a space here. Instead we isolate an exact obstruction and exclude a restricted class of potential counterexamples. Source: [Lviv chapter](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar).

Define C(A) as the set of x in the closure of some B contained in A with compact closure. The weak AC condition says that every nonclosed A has a point in C(A) outside A. The strong AC condition says that every point of the closure of A belongs to C(A).

For a T1 weak AC-space, AC is equivalent to idempotence of C. Indeed A⊆C(A)⊆closure(A), and a set stable under C is closed by weak AC. If C(C(A))⊆C(A), then C(A) is closed and contains A, so equals closure(A). The converse is immediate from ordinary closure idempotence. In a Hausdorff space, C(A) is also the union of closure(A∩K) over compact K, since compact sets are closed. Consequently weak AC is exactly the usual k-space closed-set test.

Let Q(A) be the set of points witnessed by countable subsets of A. Q is idempotent: take a countable witness in Q(A), then a countable witness in A for each of its points, and unite these countably many countable witnesses. If every compact subspace has countable tightness, then C(A)⊆Q(A). In a weak AC-space, Q(A) is therefore closed, giving countable tightness of the whole space. If additionally the space is omega-bounded (every countable subset has compact closure), then Q(A)⊆C(A), giving AC. Thus a P1012 counterexample must have either a countable subset with noncompact closure or a compact subspace without countable tightness. Countable compactness alone does not imply omega-boundedness.

The result relates the problem to the obstruction-closure machinery used for P1004 and to compact witnesses used for Efimov and D-spaces. It is a reduction and exclusion criterion, not a new solution.

[Lean](CompactApprox.lean) · [CI 48406667631](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48406667631), commit 70b0631d9bb477898b12f511a6ed97723a980e60. Five audited results, only propext, Classical.choice, Quot.sound; no sorryAx. Exact statements: ac_iff_idempotent, weakAC_iff_compact_closed_tests, countStep_idempotent, weakAC_omegaBounded_countTight, compact_count_tightness_of_weakAC.

## Compact approximation under maps (verified)

[CI 48444050145](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48444050145), commit 4fda626ca8e2248949b0e9af2c93fe6c0e0da3aa, exact source blob 6f52863985a669c97e154779bc0bc13e5d53e451. Nineteen audit prints (five previous and fourteen new), standard axioms only. Earlier failed runs superseded.

- Continuous maps to Hausdorff targets transport compact approximation witnesses. AC descends under continuous closed surjections; WAC descends under any continuous map reflecting closed preimages (in particular Hausdorff quotient maps).
- For a continuous closed surjection with compact inverse images of compact sets, between Hausdorff spaces, the image of Step of the inverse image of B equals Step B. If the map is also open, the stronger pointwise inverse-image identity holds. The closure lifting inclusion for every set characterizes openness (continuity gives the other inclusion).
- A closed map with compact fibers has compact inverse images of compact sets: finite fiber covers give universal observations open in the base, and compactness compresses these observations. This is the same finite witness mechanism as the D-kernel transfer and the P20 residual-cover proof.
- **WAC is invariant under perfect surjections from regular Hausdorff spaces to Hausdorff spaces** (weakAC_perfect_iff). The lift uses local regular shrinking away from the compact fiber trace and the compact closed-test criterion. No separate shrinking or compact-preimage premises remain.
- AC lifts if every point has a closed local neighborhood isolating it within its own fiber (ac_perfect_discrete_fiber). A regular Hausdorff domain and finite fibers supply this condition; the final finite-fiber wrapper is a follow-up. No claim that AC lifts through arbitrary perfect surjections, or that the saturated identity alone applies to arbitrary subsets.

These are derived theorems, not new numbered problem resolutions.

## Finite-fiber AC equivalence (verified)

[CI 48444563689](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48444563689) at commit 908dd9bbef4742ad7581cce02747db4a8d1b0411, blob d63a8e9fe94dac389f26a932072067d92d97487c. Two new theorems, clean audits: ac_finite_perfect_iff establishes AC(X) iff AC(Y) for continuous closed finite-to-one surjections from regular Hausdorff X to Hausdorff Y; regularity separates each point from its finite punctured fiber, and finite fibers are compact. step_open_closed_fibers discharges compact-preimage premise in the pointwise saturated Step identity for continuous open closed maps with compact fibers. Arbitrary perfect-map AC lifting is a different question; fan-product counterexample under investigation.

## Sharp failure of AC lifting even for open perfect maps (verified)

[CI 48445105802](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48445105802) succeeded, commit db124015b8f38761405951890638d1866a77dd6e, current source blob b5a9495c27b8186212db15bc9e0f3f49e5a0a01d. Thirty-one audits total, ten new, standard axioms only. All topologies, regular Hausdorff instances, compactness and non-AC witness are explicit. The earlier double-complement error 48444818547 was fixed.

Let Fan=Cone Nat be the sequential fan, with isolated points (n,m) and apex neighborhoods containing a tail of every branch, independently. Seq=Cone Unit is the compact convergent sequence. Fan is AC (a closure point at the tip not already in a set is witnessed by an unbounded subset of some compact spoke). A compact subset of Fan meets only finitely many spokes away from the tip. In Fan×Seq, take Bad={((n,m),n):n,m natural} with each factor point distinct from its tip. The pair of tips is in closure Bad, but no compact subset witnesses this closure: the first projection of a compact set meets finitely many spokes, and a neighborhood of the second tip excludes the finitely many matching indices. Hence the product is not AC. Its projection to Fan is continuous, open, closed, surjective and has compact fibers; the product is WAC by the previously verified perfect-map invariance. The theorem open_perfect_AC_counterexample explicitly conjoins all these properties. This disproves unrestricted AC ascent, while leaving WAC and the finite-fiber AC equivalences intact. This is a derived counterexample and; original P1012 archive unchanged.

Aggregate relocation repair: public helper `image_pre_sub` replaces private declaration to avoid duplicated namespace linter under archived file path. Main commit 61c5015c809efd02db43d1076d4258cf9d09f96a, blob db244b288d1a12561dfbd0ec55dc8b372bdec76b, aggregate CI 48447338802 SUCCESS; mathematical statements and proofs unchanged.

## Sharp product characterization for AC

[CI 48460232860](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48460232860) verified seven audited results, blob fb5334fea8f6dc02a2216d61cbeb0078dfe738b0. [CI 48460724096](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48460724096) verified the further two audited statements, final blob a3fa9b324d2038807918f1a5da9a93db5dbd35fa archived at ac6db3dc0f0d48841b5783ae9f8985f949d5f5ed. Arbitrary indexed fan compact traces have finite branch support. At every nonisolated point y of any Hausdorff Y, BadAt(y)={(pt(i,n),i):i≠y} accumulates at (tip,y) but not in Step. Hence AC(Cone Y × Y) iff every singleton of Y is open; discrete factors preserve AC for every Hausdorff AC space, even without regularity. For compact Hausdorff Y this is equivalent to finiteness. Thus finite fibers are sharp for universal AC lifting even among open perfect product projections. The original P1012 result is unchanged. All nine new audits standard axioms only.
