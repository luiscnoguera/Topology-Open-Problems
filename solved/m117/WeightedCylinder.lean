import Mathlib

namespace DominatedCylinder

theorem badIndexExcluded (n e h eps : ℝ) (hn : 0 ≤ n) (heps : 0 < eps)
    (hbound : n * max 0 (e - eps / 2) ≤ h)
    (hindex : 2 * h / eps < n) : e < eps := by
  by_contra! he
  have h1 : eps / 2 ≤ e - eps / 2 := by linarith
  have h2 : eps / 2 ≤ max 0 (e - eps / 2) :=
    h1.trans (le_max_right _ _)
  have h3 := mul_le_mul_of_nonneg_left h2 hn
  have h4 := (div_lt_iff₀ heps).mp hindex
  nlinarith

theorem convexError (a b f t eps : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : |a - f| < eps) (hb : |b - f| < eps) :
    |(1 - t) * a + t * b - f| < eps := by
  rw [abs_lt] at ha hb ⊢
  by_cases hz : t = 0
  · subst t
    simpa using ha
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht'
    have h1 := mul_le_mul_of_nonneg_left ha.1.le h0
    have h2 := mul_lt_mul_of_pos_left hb.1 hp
    have h3 := mul_le_mul_of_nonneg_left ha.2.le h0
    have h4 := mul_lt_mul_of_pos_left hb.2 hp
    constructor <;> nlinarith
end DominatedCylinder

#print axioms DominatedCylinder.badIndexExcluded
#print axioms DominatedCylinder.convexError
