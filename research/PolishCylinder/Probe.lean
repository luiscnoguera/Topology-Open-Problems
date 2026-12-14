import Mathlib
open Set Topology
theorem cylinderProbe {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f : α → ℕ} (hf : Continuous f) : IsCompact (f '' K) := by
  show_term bridge_discover

#print axioms cylinderProbe
