import Mathlib
set_option warningAsError true
open Set

theorem m460_open_avoids_closure {X : Type*} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (h : Disjoint U V) :
    Disjoint U (closure V) := by
  show_term bridge_search

theorem m460_prefix_tail {X : Type*} [TopologicalSpace X]
    (A B U D : Set X) (hU : IsOpen U) (hD : IsClosed D)
    (hp : closure A ⊆ U) (ht : B ⊆ D) (hd : Disjoint U D) :
    Disjoint (closure A) (closure B) := by
  show_term bridge_search

theorem m460_closed_cover {X : Type*} [TopologicalSpace X]
    (A U D : Set X) (hA : closure A ⊆ U) (hd : Disjoint U D) : Disjoint (closure A) D := by
  show_term bridge_search

#print axioms m460_open_avoids_closure
#print axioms m460_prefix_tail
#print axioms m460_closed_cover
