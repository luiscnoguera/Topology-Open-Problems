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

theorem gram_polarization (a b c : ℝ) :
    (a*a+b*b-(a-b)*(a-b))/2 = a*b := by ring

theorem curvature_gap : ((-1/2 : ℝ)*(-1/2))=1/4 := by norm_num

theorem sphere_reach_ratio (mu H r d : ℝ) (hm : 0 < mu) (hd : 0 < d)
    (h : d/2 ≤ r*(H/(2*mu))*d) (hr : r*H < mu) : False := by
  have hh : r*(H/(2*mu)) < 1/2 := by
    rw [mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2*mu)).2
    linarith
  exact nearest_contradiction d r (H/(2*mu)) hd h hh

#print axioms nearest_contradiction
#print axioms mixed_margin
#print axioms gram_polarization
#print axioms curvature_gap
#print axioms sphere_reach_ratio

end Ch49WhitneyCore
