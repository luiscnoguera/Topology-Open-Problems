import Mathlib

namespace StratumRank

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

-- The finite-dimensional codomain of a tube base/radius differential.
-- A right inverse for the original map converts the perturbation into an
-- endomorphism close to the identity. This proves actual surjectivity.
theorem perturbation_surjective [FiniteDimensional ℝ F]
    (A B : E →ₗ[ℝ] F) (R : F →ₗ[ℝ] E)
    (hR : ∀ y, A (R y) = y)
    (h : ∀ y, ‖B (R y) - A (R y)‖ ≤ (1/2 : ℝ) * ‖y‖) :
    Function.Surjective B := by
  let C : F →ₗ[ℝ] F := B.comp R
  have hi : Function.Injective C := by
    intro x y hxy
    have hz : C (x-y) = 0 := by
      rw [map_sub, hxy, sub_self]
    change B (R (x-y)) = 0 at hz
    have hh := h (x-y)
    rw [hz, hR, zero_sub, norm_neg] at hh
    have hn : ‖x-y‖ = 0 := by
      linarith [norm_nonneg (x-y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hs : Function.Surjective C :=
    LinearMap.injective_iff_surjective.mp hi
  intro y
  obtain ⟨z,hz⟩ := hs y
  exact ⟨R z, hz⟩

theorem relative_error_budget (r e a : ℝ)
    (hr : 0 < r) (ha : a ≤ 2 * e * r)
    (he' : e ≤ 1/16) :
    a ≤ r/8 := by
  have h := mul_le_mul_of_nonneg_right he' hr.le
  linarith

#print axioms perturbation_surjective
#print axioms relative_error_budget

end StratumRank
