import Mathlib

namespace RegularImplicit
set_option autoImplicit false
set_option warningAsError true

/-- Scalar core after Taylor and orthogonal projection. w is the squared chord. -/
theorem chord_chain (sigma H d w n : ℝ)
    (hs : 0 < sigma) (hd : 0 ≤ d)
    (hc : 2 * sigma * n ≤ H * w) (he : w ≤ 2 * d * n) :
    sigma * w ≤ (d * H) * w := by
  calc
    sigma * w ≤ sigma * (2 * d * n) := mul_le_mul_of_nonneg_left he (le_of_lt hs)
    _ = d * (2 * sigma * n) := by ring
    _ ≤ d * (H * w) := mul_le_mul_of_nonneg_left hc hd
    _ = (d * H) * w := by ring

theorem double_projection_impossible (sigma H d w n : ℝ)
    (hs : 0 < sigma) (hd : 0 ≤ d) (hw : 0 < w)
    (hc : 2 * sigma * n ≤ H * w) (he : w ≤ 2 * d * n)
    (hnear : d * H < sigma) : False := by
  exact (not_lt_of_ge (chord_chain sigma H d w n hs hd hc he))
    (mul_lt_mul_of_pos_right hnear hw)

theorem reach_lower_scalar (sigma H d w n : ℝ)
    (hs : 0 < sigma) (hH : 0 < H) (hd : 0 ≤ d) (hw : 0 < w)
    (hc : 2 * sigma * n ≤ H * w) (he : w ≤ 2 * d * n) :
    sigma / H ≤ d := by
  apply (div_le_iff₀ hH).2
  by_contra! hn
  exact double_projection_impossible sigma H d w n hs hd hw hc he hn

theorem zero_hessian_impossible (sigma d w n : ℝ)
    (hs : 0 < sigma) (hd : 0 ≤ d) (hw : 0 < w)
    (hc : 2 * sigma * n ≤ 0 * w) (he : w ≤ 2 * d * n) : False := by
  apply double_projection_impossible sigma 0 d w n hs hd hw hc he
  simpa using hs

theorem sphere_constant (R : ℝ) : (2 * R) / 2 = R := by ring

theorem two_readings (a b eta : ℝ) (ha : |a| ≤ eta) (hb : |b| ≤ eta) :
    |a - b| ≤ 2 * eta := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem cloud_bridge {X : Type} [MetricSpace X] (x y z : X) (a b : ℝ)
    (ha : dist x y ≤ a) (hb : dist y z ≤ b) :
    dist x z ≤ a + b :=
  (dist_triangle x y z).trans (add_le_add ha hb)

theorem two_stage_budget (a b d : ℝ) (h : d ≤ 2 * a + 2 * b) :
    d ≤ 2 * (a + b) := by linarith

#print axioms chord_chain
#print axioms double_projection_impossible
#print axioms reach_lower_scalar
#print axioms zero_hessian_impossible
#print axioms sphere_constant
#print axioms two_readings
#print axioms cloud_bridge
#print axioms two_stage_budget
end RegularImplicit
