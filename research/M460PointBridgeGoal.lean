import Mathlib

set_option warningAsError true
open Set

theorem m460_compact_cut_goal {H : Type*} [TopologicalSpace H]
    {K : Set H} (hK : IsCompact K) (C : ℕ → Set H)
    (hc : ∀ n, IsClosed (C n))
    (h : K ∩ (⋂ n, C n) = ∅) :
    ∃ t : Finset ℕ, K ∩ (⋂ n ∈ t, C n) = ∅ := by
  show_term bridge_search

#print axioms m460_compact_cut_goal
