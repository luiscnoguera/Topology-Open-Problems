import Mathlib
set_option warningAsError true
open Set

theorem m460_cover_complement {X I : Type*} (A : Set X) (D : I → Set X)
    (h : A ∩ (⋂ i, D i) = ∅) : A ⊆ ⋃ i, (D i)ᶜ := by
  show_term bridge_search

theorem m460_closed_tail {X : Type*} [TopologicalSpace X]
    (T D : Set X) (hT : T ⊆ D) (hD : IsClosed D) :
    closure T ⊆ D := by
  show_term bridge_search

theorem m460_countable_code {X : Type*} (U : ℕ → Set X) (p : X)
    (h : ∀ n, p ∉ U n) : p ∉ ⋃ n, U n := by
  show_term bridge_search

theorem m460_common_generator {X I : Type*} (A : Set X) (D : I → Set X)
    (h : (A ∩ ⋂ i, D i).Nonempty) (i : I) :
    (A ∩ D i).Nonempty := by
  show_term bridge_search

#print axioms m460_cover_complement
#print axioms m460_closed_tail
#print axioms m460_countable_code
#print axioms m460_common_generator
