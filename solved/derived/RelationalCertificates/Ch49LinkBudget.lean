import Mathlib

namespace LinkBudget

theorem radial_root_ratio (e r R : ℝ) (he : 0 ≤ e)
    (he' : e ≤ 1/16) (hr : 0 ≤ r)
    (hlo : (1-e)*r ≤ R) (hhi : R ≤ (1+e)*r) :
    r ≤ 2*R ∧ |r-R| ≤ 2*e*R := by
  have h₁ := mul_le_mul_of_nonneg_right he' hr
  have h₂ : r ≤ 2*R := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ he
  refine ⟨h₂, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

theorem implicit_derivative (e r v : ℝ) (he : 0 ≤ e)
    (he' : e ≤ 1/16) (hr : 0 ≤ r)
    (h : (1-3*e)*|v| ≤ 3*e*r) :
    |v| ≤ 4*e*r := by
  have hp : 0 ≤ |v| := abs_nonneg v
  have h₁ := mul_le_mul_of_nonneg_right he' hp
  linarith

theorem link_budget (e r R a b c : ℝ) (he : 0 ≤ e)
    (he' : e ≤ 1/16) (hr : r ≤ 2*R) (hR : 0 ≤ R)
    (ha : a ≤ 2*e*R) (hb : b ≤ 8*e*R)
    (hc : c ≤ e*(r+b)) :
    a+b+c ≤ 16*e*R := by
  have h₁ := mul_le_mul_of_nonneg_left hr he
  have h₂ := mul_le_mul_of_nonneg_left hb he
  have h₃ := mul_le_mul_of_nonneg_right he' (mul_nonneg he hR)
  nlinarith

#print axioms radial_root_ratio
#print axioms implicit_derivative
#print axioms link_budget

end LinkBudget
