-- New finite-removal obligations, independent of the integrated theorem.
open Set

theorem removeMaskClosed {X : Type*} [TopologicalSpace X]
    (C D : Set X) (hC : IsClosed C) (hD : IsOpen D) :
    IsClosed (C \ D) := by
  show_term bridge_discover

#print axioms removeMaskClosed

theorem removeMaskOpen {X : Type*} [TopologicalSpace X]
    (C D : Set X) (hC : IsOpen C) (hD : IsClosed D) :
    IsOpen (C \ D) := by
  show_term bridge_discover

#print axioms removeMaskOpen

theorem removeInvisible {X : Type*}
    (R C D : Set X) : (R ∪ D) ∩ (C \ D) ⊆ R ∩ C := by
  show_term bridge_discover

#print axioms removeInvisible
