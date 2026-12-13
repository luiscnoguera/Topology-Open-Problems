import Mathlib
open Set Topology
theorem graphClosureExclusion {X : Type*} [TopologicalSpace X]
    (R U : Set X) (h : R ⊆ Uᶜ) (hU : IsOpen U) :
    closure R ⊆ Uᶜ := by
  show_term bridge_discover
#print axioms graphClosureExclusion
