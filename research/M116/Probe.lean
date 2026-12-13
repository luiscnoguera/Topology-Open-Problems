import Mathlib
theorem positiveTailStep (s H : ℝ) (h1 : s ≤ s+1) (h2 : s ≤ H) :
    s ≤ min (s+1) H := by
  show_term bridge_frontier [le_min]
#print axioms positiveTailStep
