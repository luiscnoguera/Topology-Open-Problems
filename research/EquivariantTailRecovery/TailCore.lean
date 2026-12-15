import Mathlib

namespace EquivariantTail

theorem quartic (a b : ℝ) :
    (a+b)^4+(a-b)^4-2*a^4-2*b^4 = 12*a^2*b^2 := by ring

theorem quartic_zero_iff (a b : ℝ) :
    (a+b)^4+(a-b)^4-2*a^4-2*b^4 = 0 ↔ a*b = 0 := by
  rw [quartic]
  constructor
  · intro h
    have h' : (a*b)^2 = 0 := by
      calc
        (a*b)^2 = (12*a^2*b^2)/12 := by ring
        _ = 0 := by rw [h]; norm_num
    have hm : (a*b)*(a*b) = 0 := by simpa [pow_two] using h'
    rcases mul_eq_zero.mp hm with e | e <;> exact e
  · intro h
    have he : 12*a^2*b^2 = 12*(a*b)^2 := by ring
    rw [he,h]
    norm_num

theorem separator_collision (z ε : ℝ) (h1 : |z-1| < ε)
    (h2 : |z| < ε) (hε : ε ≤ 1/2) : False := by
  have a := (abs_lt.mp h1).1
  have b := (abs_lt.mp h2).2
  linarith

#print axioms quartic
#print axioms quartic_zero_iff
#print axioms separator_collision
end EquivariantTail
