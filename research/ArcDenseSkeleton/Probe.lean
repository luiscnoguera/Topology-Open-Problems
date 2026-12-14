import Mathlib
open Set Topology
theorem cutProbe {X : Type*} [MetricSpace X] (u v p : X) :
    dist u v ≤ dist u p + dist p v := by
  show_term bridge_discover
#print axioms cutProbe
