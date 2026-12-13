import Mathlib
open Set MeasureTheory
theorem dimensionCarrierBridge {X : Type*} [EMetricSpace X]
    (D C : Set X) (h : D ⊆ C) : dimH D ≤ dimH C := by
  show_term bridge_frontier [dimH_mono]
#print axioms dimensionCarrierBridge
