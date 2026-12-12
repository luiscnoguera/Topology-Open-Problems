import Mathlib
set_option warningAsError true
open Set

theorem m460_compact_projection {X H : Type*}
    [TopologicalSpace X] [TopologicalSpace H] [CompactSpace H]
    (B : Set (X × H)) :
    IsClosed (Prod.fst '' closure B) := by
  show_term bridge_search

theorem m460_same_code {X H : Type*} (K : X → Set H)
    (W : ℕ → Set H) (D : ℕ → Set X) :
    {q | (K q ∩ ⋂ n, W n).Nonempty} ∩ (⋃ n, D n) ⊆
      ⋃ n, {q | (K q ∩ W n).Nonempty} ∩ D n := by
  show_term bridge_search

theorem m460_closed_pullback {X : Type*} (t s : TopologicalSpace X)
    (h : t ≤ s) (A : Set X) :
    @closure X t A ⊆ @closure X s A := by
  show_term bridge_search

#print axioms m460_compact_projection
#print axioms m460_same_code
#print axioms m460_closed_pullback
