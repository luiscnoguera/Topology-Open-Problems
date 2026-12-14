import Mathlib
open Set Topology
theorem polishTailProbe {α : Type*} [TopologicalSpace α] {s : ℕ → Set α}
    (h : ∀ n, IsClosed (s n)) : IsClosed (⋂ n, s n) := by
  show_term bridge_discover
#print axioms polishTailProbe
