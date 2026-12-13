-- Local terms in the compact-tail stabilization proof.
open Set

theorem tailCutOpen {X : Type*} [TopologicalSpace X]
    (V D : Set X) (hV : IsOpen V) (hD : IsOpen D) :
    IsOpen (V ∩ D) := by
  show_term bridge_discover

#print axioms tailCutOpen

theorem tailFiniteClosed {X : Type*} [TopologicalSpace X]
    (C D : Set X) (hC : IsClosed C) (hD : IsClosed D) :
    IsClosed (C ∩ D) := by
  show_term bridge_discover

#print axioms tailFiniteClosed

theorem tailTestMonotone {X : Type*} (V C D : Set X) (h : D ⊆ C) :
    V ∩ D ⊆ V ∩ C := by
  show_term bridge_discover

#print axioms tailTestMonotone
