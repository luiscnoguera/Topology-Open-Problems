import Mathlib
set_option warningAsError true
open Set

theorem m460_projection_map {X H : Type*}
    [TopologicalSpace X] [TopologicalSpace H] [CompactSpace H] :
    IsClosedMap (Prod.fst : X × H → X) := by
  show_term bridge_search

theorem m460_witness_closure {H : Type*} [TopologicalSpace H]
    (T W : Set H) (hTW : T ⊆ W) (hW : IsClosed W) :
    closure T ⊆ W := by
  show_term bridge_search

theorem m460_code_projection {H : Type*} (W : ℕ → Set H)
    (x : H) (h : x ∈ ⋂ n, W n) (n : ℕ) : x ∈ W n := by
  show_term bridge_search

theorem m460_regression_stage {H : Type*} [TopologicalSpace H]
    (K : Set H) (hK : IsCompact K) (C : ℕ → Set H)
    (hc : ∀ n, IsClosed (C n)) (ha : Antitone C)
    (h : K ∩ (⋂ n, C n) = ∅) :
    ∃ N, K ∩ C N = ∅ := by
  show_term bridge_search

#print axioms m460_projection_map
#print axioms m460_witness_closure
#print axioms m460_code_projection
#print axioms m460_regression_stage
