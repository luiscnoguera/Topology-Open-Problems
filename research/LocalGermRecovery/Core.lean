import Mathlib
open Set Topology

theorem evenPairGrowth (s b c : ℤ) (hs : 1 ≤ s) (hbc : b < c) :
    1 < s - b + c := by omega

theorem oddPairNegative (s b c : ℤ) (hs : s ≤ 0) (hbc : b < c) :
    s + b - c < 0 := by omega

theorem germProfileInequalities (r : ℝ) (hr : 3 ≤ r) :
    r < r*(r+1)/2 ∧ r*(r+1)/2 < r*(r*r+5)/6 ∧
    r*(r*r+5)/6 < r*(r*(r+1)/2) := by
  have hp : 0 < r := by linarith
  have ha : 1 < (r+1)/2 := by linarith
  have hb : (r+1)/2 < (r*r+5)/6 := by
    nlinarith [sq_nonneg (r-3)]
  have hc : (r*r+5)/6 < r*(r+1)/2 := by nlinarith [sq_nonneg r]
  have h1 := mul_lt_mul_of_pos_left ha hp
  have h2 := mul_lt_mul_of_pos_left hb hp
  have h3 := mul_lt_mul_of_pos_left hc hp
  constructor
  · nlinarith only [h1]
  constructor
  · nlinarith only [h2]
  · nlinarith only [h3]

theorem productProfileFactors (r w m s t : ℝ)
    (hr : 0 < r) (hrw : r ≤ w) (hm : m < r*w)
    (hs : s = r ∨ s = w) (ht : t = r ∨ t = w) (he : s*t = m) :
    s = r ∧ t = r := by
  rcases hs with h|h <;> rcases ht with k|k
  · exact ⟨h,k⟩
  · rw [h,k] at he
    exfalso
    exact (ne_of_lt hm) he.symm
  · rw [h,k,mul_comm w r] at he
    exfalso
    exact (ne_of_lt hm) he.symm
  · have hw0 : 0 ≤ w := le_trans hr.le hrw
    have hge := mul_le_mul_of_nonneg_right hrw hw0
    rw [h,k] at he
    exfalso
    exact (not_lt_of_ge (he ▸ hge)) hm

#print axioms evenPairGrowth
#print axioms oddPairNegative
#print axioms germProfileInequalities
#print axioms productProfileFactors
