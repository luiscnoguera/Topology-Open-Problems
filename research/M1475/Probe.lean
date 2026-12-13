import Mathlib
open Set Topology
theorem graphClosureExclusion {X : Type*} [TopologicalSpace X]
    (R B : Set X) (h : R ⊆ B) (hB : IsClosed B) :
    closure R ⊆ B := by
  show_term bridge_frontier [closure_minimal]
#print axioms graphClosureExclusion
