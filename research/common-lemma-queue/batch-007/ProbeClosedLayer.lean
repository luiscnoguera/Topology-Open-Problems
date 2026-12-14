import Mathlib
open Set
theorem closedLayerOpen {X : Type*} [TopologicalSpace X] (U C : Set X)
    (hU : IsOpen U) (hC : IsClosed C) : IsOpen (U \ C) := by
  show_term bridge_discover
#print axioms closedLayerOpen
