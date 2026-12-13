import Mathlib
theorem positiveTailStep (s H : ℝ) (h1 : s ≤ s+1) (h2 : s ≤ H) :
    s ≤ min (s+1) H := by
  exact le_min h1 h2
#print axioms positiveTailStep
