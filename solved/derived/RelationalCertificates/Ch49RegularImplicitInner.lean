import Mathlib

namespace RegularImplicitInner
open scoped InnerProductSpace
set_option autoImplicit false
set_option warningAsError true

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact squared chord identity for two equally distant points. -/
theorem equal_distance_chord (z p q : E) (heq : ‖z - p‖ = ‖z - q‖) :
    ‖q - p‖ ^ 2 = 2 * ⟪z - p, q - p⟫_ℝ := by
  have hvec : (z - p) - (q - p) = z - q := by abel
  have h := norm_sub_sq_real (z - p) (q - p)
  rw [hvec, ← heq] at h
  linarith

/-- Tangent-normal decomposition and Cauchy-Schwarz, before Taylor's estimate. -/
theorem chord_projection_bound (z p q t n : E)
    (heq : ‖z - p‖ = ‖z - q‖) (hdecomp : q - p = t + n)
    (horth : ⟪z - p, t⟫_ℝ = 0) :
    ‖q - p‖ ^ 2 ≤ 2 * ‖z - p‖ * ‖n‖ := by
  have hid := equal_distance_chord z p q heq
  have hi : ⟪z - p, q - p⟫_ℝ = ⟪z - p, n⟫_ℝ := by
    rw [hdecomp, inner_add_right, horth, zero_add]
  rw [hi] at hid
  calc
    ‖q - p‖ ^ 2 = 2 * ⟪z - p, n⟫_ℝ := hid
    _ ≤ 2 * (‖z - p‖ * ‖n‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)
    _ = 2 * ‖z - p‖ * ‖n‖ := by ring

/-- Exclude two equal-distance points from a certified normal-chord estimate.
The Taylor and stationarity hypotheses are not formalized here. -/
theorem two_projections_excluded (z p q t n : E) (sigma H : ℝ)
    (hs : 0 < sigma) (hne : q ≠ p)
    (heq : ‖z - p‖ = ‖z - q‖) (hdecomp : q - p = t + n)
    (horth : ⟪z - p, t⟫_ℝ = 0)
    (hc : 2 * sigma * ‖n‖ ≤ H * ‖q - p‖ ^ 2)
    (hnear : ‖z - p‖ * H < sigma) : False := by
  have hn : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hw : 0 < ‖q - p‖ ^ 2 := sq_pos_of_pos hn
  have hb := chord_projection_bound z p q t n heq hdecomp horth
  have hchain : sigma * ‖q - p‖ ^ 2 ≤ (‖z - p‖ * H) * ‖q - p‖ ^ 2 := by
    calc
      sigma * ‖q - p‖ ^ 2 ≤ sigma * (2 * ‖z - p‖ * ‖n‖) :=
        mul_le_mul_of_nonneg_left hb (le_of_lt hs)
      _ = ‖z - p‖ * (2 * sigma * ‖n‖) := by ring
      _ ≤ ‖z - p‖ * (H * ‖q - p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ = (‖z - p‖ * H) * ‖q - p‖ ^ 2 := by ring
  exact (not_lt_of_ge hchain) (mul_lt_mul_of_pos_right hnear hw)

#print axioms equal_distance_chord
#print axioms chord_projection_bound
#print axioms two_projections_excluded
end RegularImplicitInner
