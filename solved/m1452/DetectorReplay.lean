import Mathlib
open Set MeasureTheory
theorem dimensionCarrierBridge {X : Type*} [EMetricSpace X]
    (D C : Set X) (h : D ⊆ C) : dimH D ≤ dimH C := by
  exact dimH_mono h
#print axioms dimensionCarrierBridge
