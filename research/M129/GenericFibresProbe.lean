import Mathlib
open Set Topology
theorem closedProjectedTest {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (q : X → Y) (hq : Continuous q)
    (C : Set X) (hC : IsClosed C) : IsClosed (q '' C) := by
  show_term bridge_discover
#print axioms closedProjectedTest

theorem closedCorePoint {X : Type*} [TopologicalSpace X]
    (C : Set X) (hC : IsClosed C) (x : X) (hx : x ∈ closure C) : x ∈ C := by
  show_term bridge_discover
#print axioms closedCorePoint
