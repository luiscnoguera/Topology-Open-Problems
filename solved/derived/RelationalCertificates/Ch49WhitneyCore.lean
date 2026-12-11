import Mathlib

namespace Ch49WhitneyCore

theorem nearest_contradiction (d r C : ℝ) (hd : 0 < d)
    (h : d / 2 ≤ r*C*d) (hr : r*C < 1/2) : False := by
  have hh := mul_lt_mul_of_pos_right hr hd
  linarith

theorem mixed_margin (m a b : ℝ) (h : m ≤ a+b)
    (ha : |a| ≤ m/2) : m/2 ≤ b := by
  have hh := (abs_le.mp ha).2
  linarith

theorem gram_polarization (a b : ℝ) :
    (a*a+b*b-(a-b)*(a-b))/2 = a*b := by ring

theorem curvature_gap : ((-1/2 : ℝ)*(-1/2))=1/4 := by norm_num

theorem sphere_reach_ratio (mu H r d : ℝ) (hm : 0 < mu) (hd : 0 < d)
    (h : d/2 ≤ r*(H/(2*mu))*d) (hr : r*H < mu) : False := by
  have hh : r*(H/(2*mu)) < 1/2 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2*mu)).2
    linarith
  exact nearest_contradiction d r (H/(2*mu)) hd h hh

theorem squared_difference (a b h B : ℝ) (hh : 0 ≤ h)
    (hab : |a-b| ≤ h) (hsum : |a+b| ≤ B) :
    |a^2-b^2| ≤ h*B := by
  rw [show a^2-b^2 = (a-b)*(a+b) by ring, abs_mul]
  exact mul_le_mul hab hsum (abs_nonneg _) hh

theorem cusp_contact_identity (a x y : ℝ) :
    (a+x^2)*(-x^3*(1-x))+y*y = y^2-x^3*(a+x^2)*(1-x) := by ring

#print axioms cusp_contact_identity
#print axioms squared_difference
#print axioms nearest_contradiction
#print axioms mixed_margin
#print axioms gram_polarization
#print axioms curvature_gap
#print axioms sphere_reach_ratio

end Ch49WhitneyCore
