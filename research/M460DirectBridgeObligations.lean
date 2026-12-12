import Mathlib
set_option warningAsError true
open Set

theorem m460_empty_is_disjoint {X : Type*} (A B : Set X)
    (h : A ∩ B = ∅) : Disjoint A B := by
  show_term bridge_search

theorem m460_compl_inter {X I : Type*} (D : I → Set X) :
    (⋂ i, D i)ᶜ = ⋃ i, (D i)ᶜ := by
  show_term bridge_search

theorem m460_tail_closure {X : Type*} [TopologicalSpace X]
    (T D : Set X) (hT : T ⊆ D) (hD : IsClosed D) :
    closure T ⊆ D := by
  show_term bridge_search

theorem m460_boundary_avoidance {X : Type*} [TopologicalSpace X]
    (U V : Set X) (hV : IsOpen V) (h : Disjoint V U) :
    Disjoint V (closure U) := by
  show_term bridge_search

#print axioms m460_empty_is_disjoint
#print axioms m460_compl_inter
#print axioms m460_tail_closure
#print axioms m460_boundary_avoidance
