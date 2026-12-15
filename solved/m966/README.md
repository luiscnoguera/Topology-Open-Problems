# m966 — The weak ball need not be the maximal equivariant compactification

Chapter 43, Question 2.5, [draft PDF p.433](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=433). **Negative in ZFC; alternative project proof.** For the real separable reflexive space ℓ⁴, the quartic norm defect detects disjoint coordinate supports and hence recovers signed coordinate atoms under surjective linear isometries. The invariant continuous supremum-norm observer takes different constant values on two unit-vector sequences converging weakly to zero, so it cannot extend continuously to the weak ball.

[Complete written proof](../../research/EquivariantTailRecovery/README.md). Earlier negative answers: Pestov (2017), §6.5 using Jarosz renorming, [TBE-OP-2409](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp2409.html) using ℝ × ℓ²; related results of Ibarlucía–Megrelishvili (2021), Theorem 4.12. No priority claim.

[Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358) at `07298fb52adb42159654a7fb7d22de4f62c1e894` passed three declarations in [TailCore.lean](../../research/EquivariantTailRecovery/TailCore.lean), with warnings as errors and standard axioms only. This does not formalize the full Banach-space or compactification argument. Shared application to [m972](../m972/README.md).
