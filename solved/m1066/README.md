# m1066 · Arithmetic obstruction to weak mixing without FLC

**Visual proof**

- [m1066: Near-return phases test weak mixing](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/2b664eb68e37e522c296e05aee1608ddf2f33683/media/proof-series/m1066-visual-proof.mp4)


Luis Noguera research program · Clark [Chapter 46 Q13, p.464](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=474), with topological weak mixing as defined on p.463. We use a single generating planar tiling T. Write X for its translation hull.

**Yes.** Here is an integer feasibility criterion on the rational near-return vectors of T. It tests the full return data, not just the expansion factor. There is no finite decision bound. Compare [Lee and Solomyak (2019)](https://doi.org/10.3934/dcds.2019130) for results involving the expansion spectrum and rigidity. We do not require rigidity or identify measurable and continuous eigenvalues.

### Compact metric version

Enumerate rational planar translations q_i starting at i=1. Tabulate the triples (i,j,m) for which q_i·T and q_j·T are closer than 1/m. This is the geometric input. For each difference write q_i−q_j=v/D with v integral and D a positive integer.

The condition for **weak mixing** is the following. For every positive integer B and every sequence of positive integers b_k there is a finite n such that the following simultaneous integer inequalities have **no** solution. Use variables H≥1, p in ℤ² and one integer z per active triple (i,j,k), with 1≤i,j,k≤n. Activate the triple when (i,j,b_k) is tabulated.

    H ≤ B max(|p₁|,|p₂|),     max(|p₁|,|p₂|) ≤ BH,
    k |p·v − HDz| ≤ HD.

Even the apparently unbounded search at fixed n reduces to finite rational linear feasibility: divide by H, bound |z| by B times the ℓ¹ norm of v/D plus one, split the lower bound into four half-spaces and clear denominators of any rational feasible point. A nonempty rational polytope has a rational point.

### Proof

As in [m1063](../m1063/README.md), a nonconstant continuous eigenfunction obstructs weak mixing. Its modulus is constant by density of the generating orbit. Normalize its value at T to one. Continuous characters of the plane are exp(2πi ξ·u), with ξ nonzero here (a trivial character forces constancy). Choose B so ξ lies strictly in the indicated max-norm annulus. Uniform continuity gives b_k forcing distance to the nearest integer of ξ·(q_i−q_j) below 1/(2k) on active pairs. On each finite trial a rational approximation p/H preserves all bounds.

Conversely, suppose every trial succeeds for fixed B and b. Take the compact real annulus 1/B ≤ ‖ξ‖∞ ≤ B. Each active triple cuts out a closed subset by requiring distance of ξ·(q_i−q_j) to ℤ at most 1/k. Enumerate constraints by triples, using the whole annulus for inactive tests. Any finite prefix holds for some p/H. [recoverParameter](../../research/ReturnTests/Compact.lean) supplies a common ξ. This is the simultaneous phase constraint underlying [m1059](../m1059/README.md), now imposed on all near returns. The phases exp(2πi ξ·q_i) agree on repeated points by letting k increase and are uniformly continuous on the dense rational orbit (chord distance ≤2π/k on active pairs). Extend to X by limits in the complete circle. Addition gives the eigenfunction equation first for rational translations of rational translates, then everywhere by continuity. Since ξ is nonzero the character is nontrivial. This proves both implications.

### If the exact-match hull is noncompact

The chapter's compactness statement for its initial tiling setting should not silently be transferred to arbitrary non-FLC exact-match metrics. Here is the corresponding arithmetic test for any metric orbit closure with continuous action. Precompute the family of subsets of ℕ consisting of indices of rational translates in each open ball. Replace b_k by a choice, for each k, of a cover of X by open balls. Activate (i,j,k) if both indices occur in the same chosen ball. All integer inequalities and quantifiers otherwise stay unchanged. Equivalently the geometric input is the collection of index-set covers induced by ball covers of the hull.

A continuous eigenfunction provides such covers with phase oscillation below 1/(2k) in circle distance measured in turns. Conversely the compact annulus argument still applies. At any point, for each k a ball of its cover contains the point and eventually every sequence approaching it. Hence phases along any rational-orbit approximation are Cauchy with the same limit for every approximation. On that open ball the extension still has chord oscillation ≤2π/k by density. This proves continuity and the same translation argument finishes. The simpler sequence version applies in the compact case by uniform continuity. Neither version assumes exact patch repetitions exhaust approximate returns.

### A scalar obstruction requiring no search over moduli

For a compact hull of a substitution fixed tiling with pure dilation θ>1 an algebraic integer, suppose two independent vectors occur between translated copies of like tiles (each pair may have its own type). If θ is not Pisot, weak mixing follows. Indeed, inflating each pair n times gives identical supertiles about corresponding interior marks with inradii tending to infinity. The corresponding translates approach each other in the hull metric. By uniform continuity a nonzero frequency would force dist(c θⁿ,ℤ)→0 for both c=ξ·v, one of which is nonzero.

For that c the nearest integers a_n satisfy the recurrence of the minimal polynomial of θ eventually: the integral residual tends to zero. Starting at such an index N, write a_(N+j) as a sum of multiples of λ^j over the distinct conjugates λ by Vandermonde inversion. Subtract c θ^(N+j). The difference tends to zero, so applying the same fixed inverse Vandermonde matrix to consecutive differences shows each residual coefficient times λ^j tends to zero. The θ coefficient before subtraction was therefore c θ^N ≠ 0 and every other coefficient at modulus ≥1 was zero. But the coefficients before subtraction are Galois conjugates by uniqueness and rationality of the integer data, a contradiction.

Credit: [Lee–Solomyak, Corollary 5.7(i)](https://arxiv.org/pdf/1804.10235#page=25) already gives the Pisot necessity for nontrivial measurable spectrum in the primitive pure-dilation setting. Our direct argument above uses continuous phases and explicit return assumptions. The general integer test does not depend on this special case.

### Verification

Complete written proof (B). Lean checks passClosedTest and recoverParameter. The hull arguments and applications are written. [Source](../../research/ReturnTests/Compact.lean) · [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49216717181) at b739d5b2766f9a38c411aa1d8172a6b7ac6ab282. The draft question was visually checked.
