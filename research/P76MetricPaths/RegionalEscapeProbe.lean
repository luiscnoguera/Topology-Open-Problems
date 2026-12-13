-- Refined frontier obligations: each premise is established locally
-- in the handwritten integrated proof, not assumed as a new theorem.
open Set

theorem closedRegionEscape {X : Type*} [TopologicalSpace X]
    (W : Set X) (E : ℕ → Set X) (hW : IsClosed (closure W))
    (hE : IsOpen (⋃ n, E n)) :
    IsClosed (closure W \ ⋃ n, E n) := by
  show_term bridge_discover

#print axioms closedRegionEscape

theorem localClosureBound {X : Type*} [TopologicalSpace X]
    (W E F : Set X) (hsub : W ∩ E ⊆ E ∩ F) :
    closure (W ∩ E) ⊆ closure (E ∩ F) := by
  show_term bridge_discover

#print axioms localClosureBound

theorem closedLindelofTrace {X : Type*} [TopologicalSpace X]
    (S F W : Set X) (hclosed : IsClosed (closure W ∩ S))
    (hL : IsLindelof (F ∩ S)) (hsub : closure W ∩ S ⊆ F ∩ S) :
    IsLindelof (closure W ∩ S) := by
  show_term bridge_discover

#print axioms closedLindelofTrace
