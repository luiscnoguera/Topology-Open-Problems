import Mathlib

namespace SimplexStability

theorem separation_survives (d e h : ℝ)
    (hd : 0 < d) (he : e < d / 2) (hh : d - 2 * e ≤ h) :
    0 < h := by
  linarith

theorem cancellation_budget (d e s x u : ℝ)
    (hd : 0 < d) (he : 0 ≤ e)
    (hx : s * d ≤ x) (hu : u ≤ 2 * e * s) :
    u ≤ (2 * e / d) * x := by
  have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * e / d by positivity)
  have hEq : (2 * e / d) * (s * d) = 2 * e * s := by
    field_simp [hd.ne']
  rw [hEq] at h
  exact hu.trans h

theorem contraction_budget (d e : ℝ) (hd : 0 < d)
    (he : e < d / 2) :
    2 * e / d < 1 := by
  apply (div_lt_iff₀ hd).2
  linarith

theorem pair_budget (d r : ℝ) (hd : 0 < d) (hr : r < d / 6) :
    0 < d - 2 * r ∧ 4 * r / (d - 2 * r) < 1 := by
  have hpos : 0 < d - 2 * r := by linarith
  refine ⟨hpos, (div_lt_iff₀ hpos).2 ?_⟩
  linarith

theorem half_distance_sharp (a b : ℝ) :
    a + (b - a) / 2 = b + (a - b) / 2 := by
  ring

#print axioms separation_survives
#print axioms cancellation_budget
#print axioms contraction_budget
#print axioms pair_budget
#print axioms half_distance_sharp

end SimplexStability
