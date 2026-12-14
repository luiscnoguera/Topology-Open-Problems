import Mathlib
open Set Topology

theorem radialRecovery (r x : ℝ) (hr : r ≠ 0) :
    (r * x) / r = x := by
  field_simp

theorem radialCancel (r x y : ℝ) (hr : r ≠ 0)
    (he : r*x = r*y) : x = y := by
  calc
    x = (r*x)/r := (radialRecovery r x hr).symm
    _ = (r*y)/r := by rw [he]
    _ = y := radialRecovery r y hr

theorem sumWidthZero (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b=0) : a=0 ∧ b=0 := by
  constructor <;> linarith

#print axioms radialRecovery
#print axioms radialCancel
#print axioms sumWidthZero
