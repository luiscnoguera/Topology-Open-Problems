import Mathlib
open Set Topology

theorem separationSurvives (a b a' b' δ ε : ℝ)
    (hsep : δ ≤ |a-b|) (ha : |a-a'| ≤ ε) (hb : |b-b'| ≤ ε)
    (hsmall : 2*ε < δ) : a' ≠ b' := by
  intro he
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rw [he] at ha'
  have hlt : |a-b| < δ := abs_lt.mpr ⟨by linarith [ha'.1, hb'.2], by linarith [ha'.2, hb'.1]⟩
  exact (not_lt_of_ge hsep) hlt

theorem sumBudgetStep (δ e s : ℝ)
    (hs : s ≤ δ / 4 - e) : s + e ≤ δ / 4 := by
  linarith

theorem middleCoordinateUnique {A B C D : Type*} (u : A → C) (v : B → D)
    (x : A) (y : B) (z z' : C × D)
    (hz : z = (u x, v y)) (hz' : z' = (u x, v y)) : z = z' :=
  hz.trans hz'.symm

#print axioms separationSurvives
#print axioms sumBudgetStep
#print axioms middleCoordinateUnique
