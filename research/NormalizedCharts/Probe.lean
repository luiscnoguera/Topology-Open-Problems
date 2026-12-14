import Mathlib
open Set Topology
theorem chartProbe {A : Type*} [PartialOrder A] {x y : A}
    (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  show_term bridge_discover
#print axioms chartProbe
