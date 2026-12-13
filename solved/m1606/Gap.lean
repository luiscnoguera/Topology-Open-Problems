import Mathlib

namespace Madrid
variable {E I : Type*} [MetricSpace E]

theorem stable_gap (a : I → E) (r : I → ℝ) (x y : E) (t : ℝ)
    (near : dist x y ≤ t) (i : I) (gap : r i + 2*t ≤ dist x (a i)) :
    r i + t ≤ dist y (a i) := by
  linarith [dist_triangle x y (a i)]

theorem stable_hit (a x y : E) (r t : ℝ) (near : dist x y ≤ t)
    (hit : dist x a + 2*t < r) : dist y a + t < r := by
  linarith [dist_triangle y x a, dist_comm y x]

#print axioms stable_gap
#print axioms stable_hit
end Madrid
