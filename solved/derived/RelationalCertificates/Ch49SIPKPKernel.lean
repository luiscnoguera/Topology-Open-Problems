import Mathlib

namespace SIPKPKernel

theorem radial_margin (r a b c d : ℝ) (hr : 0 < r)
    (ha : 3 * r / 4 ≤ a)
    (hb : -(r / 8) ≤ b)
    (hc : -(r / 6) ≤ c)
    (hd : -(r / 48) ≤ d) :
    0 < a + b + c + d := by
  linarith

theorem radial_length_budget (r s e : ℝ)
    (hs : 0 ≤ s)
    (h₁ : 3 * s ≤ 4 * r) (h₂ : e ≤ 1 / 8) :
    e * s ≤ r / 6 := by
  have h₃ : e * s ≤ (1 / 8 : ℝ) * s :=
    mul_le_mul_of_nonneg_right h₂ hs
  linarith

theorem cable_angle_budget (e x y : ℝ) (he : 0 < e) (he' : e ≤ 1 / 2)
    (hx : 2 * (1 - e) ≤ x) (hy : y ≤ 3 * e) :
    0 < x ∧ y / x ≤ 3 * e := by
  have hx' : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  refine ⟨hxpos, (div_le_iff₀ hxpos).2 ?_⟩
  have hm := mul_nonneg (show 0 ≤ 3 * e by linarith) (show 0 ≤ x - 1 by linarith)
  nlinarith

theorem unit_lift_separation (f : ℝ → ℝ) (hf : StrictMono f)
    (hper : ∀ x : ℝ, f (x + 1) = f x + 1)
    {x y : ℝ} (hxy : x < y) (hy : y < x + 1) :
    0 < f y - f x ∧ f y - f x < 1 := by
  have h₁ := hf hxy
  have h₂ := hf hy
  rw [hper x] at h₂
  constructor <;> linarith

theorem local_cost_bound (r R : ℝ) (hR : r ≤ R)
    (a b : ℝ) (ha : |a| ≤ r) (hb : |b| ≤ R) :
    |a - b| ≤ 2 * R := by
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le a, le_abs_self b]
  · linarith [le_abs_self a, neg_abs_le b]

#print axioms radial_margin
#print axioms radial_length_budget
#print axioms cable_angle_budget
#print axioms unit_lift_separation
#print axioms local_cost_bound

end SIPKPKernel
