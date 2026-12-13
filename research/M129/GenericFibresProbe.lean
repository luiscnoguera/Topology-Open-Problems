import Mathlib
open Set Topology
theorem compactProjectedTest {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (q : X → Y) (hq : Continuous q)
    (C : Set X) (hC : IsCompact C) : IsCompact (q '' C) := by
  show_term bridge_discover
#print axioms compactProjectedTest

theorem closedImageCompact {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (C : Set Y) (hC : IsCompact C) : IsClosed C := by
  show_term bridge_discover
#print axioms closedImageCompact
