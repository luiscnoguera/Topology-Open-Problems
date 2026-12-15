import Mathlib

namespace IntervalCodeRecovery

def clip (r : ℝ) : ℝ := max (-1) (min 1 r)

theorem clip_bounds (r : ℝ) : -1 ≤ clip r ∧ clip r ≤ 1 := by
  unfold clip
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clip_eq_of_interior (r : ℝ) (h : |clip r| < 1) : clip r = r := by
  have h' := abs_lt.mp h
  have hlo : -1 ≤ r := by
    by_contra hn
    have hr : r < -1 := lt_of_not_ge hn
    have hc : clip r = -1 := by
      unfold clip
      rw [min_eq_right (by linarith : r ≤ 1), max_eq_left hr.le]
    rw [hc] at h'
    exact (lt_irrefl _ h'.1)
  have hhi : r ≤ 1 := by
    by_contra hn
    have hr : 1 < r := lt_of_not_ge hn
    have hc : clip r = 1 := by
      unfold clip
      rw [min_eq_left hr.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [hc] at h'
    exact (lt_irrefl _ h'.2)
  unfold clip
  rw [min_eq_right hhi, max_eq_right hlo]

theorem clip_decode (r s : ℝ) (hs : 0 < s)
    (h : |clip (r*s)| < 1) : clip (r*s) / s = r := by
  rw [clip_eq_of_interior _ h]
  field_simp

theorem clip_scaled_bound (r s a : ℝ) (ha : 0 ≤ a) :
    |a * clip (r*s)| ≤ a := by
  rw [abs_mul, abs_of_nonneg ha]
  have h : |clip (r*s)| ≤ 1 := abs_le.mpr (clip_bounds _)
  simpa using mul_le_mul_of_nonneg_left h ha

theorem clip_continuous : Continuous clip := by
  unfold clip
  exact continuous_const.max (continuous_const.min continuous_id)

theorem interpolation_endpoints (f g : ℝ) :
    (1-0 : ℝ)*f+0*g=f ∧ (1-1 : ℝ)*f+1*g=g := by
  constructor <;> ring

#print axioms clip_bounds
#print axioms clip_eq_of_interior
#print axioms clip_decode
#print axioms clip_scaled_bound
#print axioms clip_continuous
#print axioms interpolation_endpoints
end IntervalCodeRecovery
