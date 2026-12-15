import Mathlib

namespace PathCostRecovery

/-- Real observables obey the finite concatenation budget. -/
theorem telescope_budget {X : Type*} (f : X → ℝ) (u : ℕ → X)
    (w : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, |f (u k) - f (u (k+1))| ≤ w k) :
    |f (u 0) - f (u n)| ≤ ∑ k ∈ Finset.range n, w k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      |f (u 0) - f (u (n+1))| ≤
          |f (u 0) - f (u n)| + |f (u n) - f (u (n+1))| :=
        abs_sub_le _ _ _
      _ ≤ _ := add_le_add (ih (fun k hk => h k (Nat.lt.step hk)))
        (h n (Nat.lt_succ_self n))

/-- A bounded distance coordinate is recovered by its cutoff and marker. -/
theorem cutoff_recovery (u v t : ℝ) (hv : |v| ≤ 1) :
    |u-v| ≤ |u-t*v| + |1-t| := by
  calc
    |u-v| ≤ |u-t*v| + |t*v-v| := abs_sub_le _ _ _
    _ = |u-t*v| + |1-t| * |v| := by
      rw [show t*v-v = (t-1)*v by ring, abs_mul, abs_sub_comm t 1]
    _ ≤ |u-t*v| + |1-t| := by
      exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) hv) _

/-- A uniformly finite family of active patches bounds the variation
of the supremum metric along every partition. -/
theorem finite_patch_variation {I : Type*} (s : Finset I) (n : ℕ)
    (p : ℕ → I → ℝ) (a : ℕ → ℝ) (B : ℝ)
    (ha : ∀ k ∈ Finset.range n, a k ≤ ∑ i ∈ s, p k i)
    (hp : ∀ i ∈ s, ∑ k ∈ Finset.range n, p k i ≤ B) :
    (∑ k ∈ Finset.range n, a k) ≤ (s.card : ℝ) * B := by
  calc
    (∑ k ∈ Finset.range n, a k) ≤
        ∑ k ∈ Finset.range n, ∑ i ∈ s, p k i :=
      Finset.sum_le_sum ha
    _ = ∑ i ∈ s, ∑ k ∈ Finset.range n, p k i := Finset.sum_comm
    _ ≤ ∑ i ∈ s, B := Finset.sum_le_sum hp
    _ = (s.card : ℝ) * B := by simp

#print axioms telescope_budget
#print axioms cutoff_recovery
#print axioms finite_patch_variation

end PathCostRecovery
