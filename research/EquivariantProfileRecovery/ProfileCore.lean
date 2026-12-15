import Mathlib

namespace EquivariantProfile

theorem shear_comp (g h v t : ℝ) :
    (v + t * h) + t * g = v + t * (g + h) := by ring

theorem scalar_escape (t : ℝ) (ht : t ≠ 0) :
    ∃ b : ℝ, 1 < (b+t)^2-b^2 := by
  refine ⟨t⁻¹, ?_⟩
  have h : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
  nlinarith [sq_nonneg t]

#print axioms shear_comp
#print axioms scalar_escape
end EquivariantProfile
