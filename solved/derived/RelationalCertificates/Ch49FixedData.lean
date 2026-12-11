import Mathlib

namespace FixedData

theorem scale_squeeze (a b e d s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (ha₁ : a - 2 * e ≤ s * d) (ha₂ : s * d ≤ a + 2 * e)
    (hb₁ : b - 2 * e ≤ t * d) (hb₂ : t * d ≤ b + 2 * e) :
    s * (b - 2 * e) ≤ t * (a + 2 * e) ∧
    t * (a - 2 * e) ≤ s * (b + 2 * e) := by
  constructor
  · calc
      s * (b - 2 * e) ≤ s * (t * d) := mul_le_mul_of_nonneg_left hb₁ hs.le
      _ = t * (s * d) := by ring
      _ ≤ t * (a + 2 * e) := mul_le_mul_of_nonneg_left ha₂ ht.le
  · calc
      t * (a - 2 * e) ≤ t * (s * d) := mul_le_mul_of_nonneg_left ha₁ ht.le
      _ = s * (t * d) := by ring
      _ ≤ s * (b + 2 * e) := mul_le_mul_of_nonneg_left hb₂ hs.le

theorem normalized_gap (a b e delta : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (h : delta ≤ 3 * e / a + 3 * e / b) :
    delta * (a * b) ≤ 3 * e * (a + b) := by
  have hp : 0 ≤ a * b := (mul_pos ha hb).le
  have hmul := mul_le_mul_of_nonneg_right h hp
  calc
    delta * (a * b) ≤ (3 * e / a + 3 * e / b) * (a * b) := hmul
    _ = 3 * e * (a + b) := by field_simp [ha.ne', hb.ne'] <;> ring

theorem derivative_forces_scale (u L : ℝ)
    (hu : 0 < u) (hu' : u ≤ 11 / 1000)
    (h : (7 / 2 : ℝ) ≤ (2 * L + 4) * u) : 100 < L := by
  by_contra hn
  have hL : L ≤ 100 := le_of_not_gt hn
  have h₁ : (2 * L + 4) * u ≤ 204 * u :=
    mul_le_mul_of_nonneg_right (by linarith) hu.le
  linarith

theorem scaled_alternating_gap (e L u v : ℝ) (he : 0 < e)
    (hL : 100 < L) (hgap : (17 / 10 : ℝ) * e < u - v) :
    (11 / 5 : ℝ) * e < L * (u - v) := by
  have hp : 0 < u - v := by linarith
  have hm := mul_lt_mul_of_pos_right hL hp
  linarith

theorem acquisition_budget (d v delta : ℝ)
    (hv₁ : v ≤ d + delta / 4) (hv₂ : d ≤ v + delta / 4) :
    (d ≤ delta / 4 → v ≤ delta / 2) ∧
    (v ≤ delta / 2 → d ≤ 3 * delta / 4) := by
  constructor <;> intro h <;> linarith

theorem cluster_separation (gap delta : ℝ)
    (h : 4 * delta < gap) :
    2 * delta < gap - 2 * delta := by
  linarith

#print axioms acquisition_budget
#print axioms cluster_separation
#print axioms scale_squeeze
#print axioms normalized_gap
#print axioms derivative_forces_scale
#print axioms scaled_alternating_gap

end FixedData
