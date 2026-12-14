import Mathlib
open Set

theorem closedTrace {X : Type*} [TopologicalSpace X] (A D : Set X)
    (hD : IsClosed D) : IsClosed (Subtype.val ⁻¹' D : Set A) := by
  show_term bridge_discover
#print axioms closedTrace
