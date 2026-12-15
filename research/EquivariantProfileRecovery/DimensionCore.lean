import Mathlib

namespace SignedPairDimension

theorem signed_bound (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b ≤ a / 4) (hu : |u| ≤ a / 2) (hv : |v| ≤ b / 2) :
    |u - v| ≤ a - b := by
  have ht : |u - v| ≤ |u| + |v| := abs_sub u v
  linarith

theorem signed_sum_term (a : ℝ) : a * (if 0 ≤ a then (1 : ℝ) else -1) = |a| := by
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (lt_of_not_ge h)]
    ring

theorem monotone_step (a b : ℝ) (h : a ≤ b) : |b - a| = b - a := by
  exact abs_of_nonneg (sub_nonneg.mpr h)

theorem clopen_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (s : Set Y) (hs : IsClopen s) :
    IsClopen (f ⁻¹' s) := ⟨hs.1.preimage hf, hs.2.preimage hf⟩

#print axioms signed_bound
#print axioms signed_sum_term
#print axioms monotone_step
#print axioms clopen_pullback

end SignedPairDimension
