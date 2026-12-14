import Mathlib
open Set Metric
theorem observationProbe {Y : Type*} [MetricSpace Y] {S T : Set Y} {a : Y}
    (ha : a ∈ S) (hfin : EMetric.hausdorffEdist S T ≠ ⊤) :
    infDist a T ≤ hausdorffDist S T := by
  show_term bridge_discover
#print axioms observationProbe
