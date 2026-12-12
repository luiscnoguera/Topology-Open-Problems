import Mathlib
set_option warningAsError true
open Set

theorem m460_residual_cover {X I : Type*} (L P : Set X) (D : I → Set X)
    (h : L ∩ (⋂ i, D i) ⊆ P) :
    L \ P ⊆ ⋃ i, (D i)ᶜ := by
  show_term bridge_search

theorem m460_cut_countable {X I : Type*} (C : Set X) (D : I → Set X)
    (s : Set I) (h : C ⊆ ⋃ i ∈ s, (D i)ᶜ) :
    C ∩ (⋂ i ∈ s, D i) = ∅ := by
  show_term bridge_search

theorem m460_closure_boundary {X : Type*} [TopologicalSpace X]
    (U : Set X) (hU : IsOpen U) : IsClosed (closure U \ U) := by
  show_term bridge_search

theorem m460_prefix_tail_cut {X : Type*} [TopologicalSpace X]
    (A T U D : Set X) (hA : closure A ⊆ U) (hT : T ⊆ D)
    (hD : IsClosed D) (hdis : Disjoint U D) :
    Disjoint (closure A) (closure T) := by
  show_term bridge_search

#print axioms m460_residual_cover
#print axioms m460_cut_countable
#print axioms m460_closure_boundary
#print axioms m460_prefix_tail_cut
