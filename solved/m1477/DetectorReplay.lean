import Mathlib
open Set Topology
theorem finiteHullInterior {X : Type*} [TopologicalSpace X]
    (V H : Set X) (h : V ⊆ H) (hV : IsOpen V) :
    V ⊆ interior H := by
  exact interior_maximal h hV
#print axioms finiteHullInterior
