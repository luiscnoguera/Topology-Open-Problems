import Mathlib
open Set Topology
theorem closedOscillationTransfer {H : Type*} [TopologicalSpace H]
    (A B : Set H) (h : A ⊆ B) (hB : IsClosed B) :
    closure A ⊆ B := by
  show_term bridge_discover
#print axioms closedOscillationTransfer
