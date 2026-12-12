import Mathlib
set_option warningAsError true
open Set

theorem m460_tail_in_closed {X : Type*} [TopologicalSpace X]
    (B D : Set X) (ht : B ⊆ D) (hD : IsClosed D) :
    closure B ⊆ D := by
  show_term bridge_search

theorem m460_disjoint_restrict {X : Type*}
    (A B U D : Set X) (hp : A ⊆ U) (ht : B ⊆ D) (hd : Disjoint U D) :
    Disjoint A B := by
  show_term bridge_search

#print axioms m460_tail_in_closed
#print axioms m460_disjoint_restrict
