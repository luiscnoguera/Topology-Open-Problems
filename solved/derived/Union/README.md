# Finite union: shared-scale saturation and improved ordinal bound

Verified in Lean 4.19/mathlib v4.19.0 at commit cd208e5bb00f36e407a1b455e7b1c0db014024be, [CI 48372783094](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48372783094). All eleven printed theorem audits use only propext, Classical.choice, Quot.sound. The result concerns Satkiewicz's finite-sum question (§3.5, https://arxiv.org/abs/1310.1258); optimality and prior-art assessment remain separate.

Let X=A union B with inherited metrics, alpha=trasdim A and beta=trasdim B ordinal-valued. Then

    trasdim X <= min(beta+alpha, alpha+beta).

**Shared-scale witness.** If a set of requested scales a union {k} is feasible for A, choose its cover F. At scale k its family has a nonnegative mesh bound D. Choose an integer c>=max(k,2k+D). Any later scale set b containing k and disjoint from a may be mapped into an inflated set of scales for B, via g with g(r)>=r and g(k)>=c. A B-cover at these inflated scales can be combined with F. At k saturate the B-family G(g(k)) by the A-family F(k), at scales of a retain the A-families, and at other scales of b use G(g(r)). Saturation absorbs each A-member meeting a k-neighborhood of a B-member into that B-member. Distinct B-members cannot attract the same A-member by the separation 2k+D. Distinct absorbed families remain k-separated, as do isolated A-members. Mesh remains bounded by max(D,2(D+k)+E), where E bounds the B-family. All points are covered.

**Ordinal scheduler.** While the consumed scales s remain infeasible for A, label the state beta+rho_A(s). At the first new scale k making A feasible, store the shared certificate above. The B-obstruction must already contain the singleton {c}, otherwise the union would be feasible. Its rank is strictly below beta, so switching to rho_B({c}) strictly decreases the label even without an extra successor term. Every further scale r is assigned a new maximum image g(r) at least r, preserving all older images (extend_scale_map). If the B-image became feasible, the shared witness would make the union feasible. Thus each subsequent bad extension decreases the B-rank. The rank budget theorem yields beta+alpha; swap A and B for the minimum.

**Consequences and limits.** When one factor has finite rank n and the other infinite rank beta, n+beta=beta; restriction of covers to B gives the opposite inequality. The formal theorem finite_infinite_union_exact proves equivalence of ordinal upper bounds at beta>=omega, assuming A is bounded by n. The mixed case already followed from the earlier sequential estimate by absorption; the new general estimate removes a successor. For two finite ranks use the classical finite-union asdim maximum theorem; for two infinite ranks, the general maximum bound is not established by this argument. Example alpha=beta=omega gives upper bound omega*2, not omega. No novelty or optimality claim.

Lean: [OrdinalUnion.lean](OrdinalUnion.lean), theorems shared_certificate, extend_scale_map, shared_union_root_bound, shared_union_symmetric, finite_infinite_union_exact.

[Verification](verification.md)
