import Mathlib
theorem positiveErrorWeight (n e eps : ℝ) (hn : 0 ≤ n)
    (h : eps / 2 ≤ max 0 (e - eps / 2)) :
    n * (eps / 2) ≤ n * max 0 (e - eps / 2) := by
  show_term bridge_discover
#print axioms positiveErrorWeight
