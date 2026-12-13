import Mathlib
open Set Filter Topology
theorem rectangleClosedComplement {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (U : Set X) (V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) :
    IsClosed (U ×ˢ V)ᶜ := by
  show_term bridge_discover
#print axioms rectangleClosedComplement
