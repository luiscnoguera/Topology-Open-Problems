import Mathlib
open Set Topology
theorem compactRestrictionImage {T M : Type*} [TopologicalSpace T]
    [TopologicalSpace M] (r : T → M) (hr : Continuous r)
    (C : Set T) (hC : IsCompact C) : IsCompact (r '' C) := by
  show_term bridge_discover
#print axioms compactRestrictionImage

theorem compactRestrictionClosed {M : Type*} [TopologicalSpace M] [T2Space M]
    (C : Set M) (hC : IsCompact C) : IsClosed C := by
  show_term bridge_discover
#print axioms compactRestrictionClosed
