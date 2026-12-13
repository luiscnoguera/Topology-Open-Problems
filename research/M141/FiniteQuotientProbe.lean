import Mathlib
open Set Topology
theorem compactRestrictionClosed {T M : Type*} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace M] [T2Space M] (r : T → M) (hr : Continuous r)
    (C : Set T) (hC : IsClosed C) : IsClosed (r '' C) := by
  show_term bridge_discover
#print axioms compactRestrictionClosed
