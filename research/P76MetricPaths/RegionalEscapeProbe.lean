-- Standalone obligations used in the new regional thinning proof.
open Set

theorem closedRegionEscape {X : Type*} [TopologicalSpace X]
    (W : Set X) (E : ℕ → Set X) (hE : ∀ n, IsOpen (E n)) :
    IsClosed (closure W \ ⋃ n, E n) := by
  show_term bridge_discover

#print axioms closedRegionEscape

theorem localClosureBound {X : Type*} [TopologicalSpace X]
    (W E F G : Set X) (hW : W ⊆ F) (hE : closure (E ∩ F) ⊆ G) :
    closure (W ∩ E) ⊆ G := by
  show_term bridge_discover

#print axioms localClosureBound

theorem closedLindelofTrace {X : Type*} [TopologicalSpace X]
    (S F W : Set X) (hS : IsClosed S)
    (hL : IsLindelof (F ∩ S)) (hW : closure W ⊆ F) :
    IsLindelof (closure W ∩ S) := by
  show_term bridge_discover

#print axioms closedLindelofTrace
