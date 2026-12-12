import Mathlib
set_option warningAsError true
open Set

theorem m460_finite_obligation {H : Type*} [TopologicalSpace H]
    (K : Set H) (hK : IsCompact K) (C : ℕ → Set H)
    (hc : ∀ n, IsClosed (C n)) (h : K ∩ (⋂ n, C n) = ∅) :
    ∃ t : Finset ℕ, K ∩ (⋂ n ∈ t, C n) = ∅ := by
  show_term bridge_search

theorem m460_projection_obligation {X H : Type*}
    [TopologicalSpace X] [TopologicalSpace H] [CompactSpace H]
    (B : Set (X × H)) :
    IsClosed (Prod.fst '' closure B) := by
  show_term bridge_search

#print axioms m460_finite_obligation
#print axioms m460_projection_obligation
