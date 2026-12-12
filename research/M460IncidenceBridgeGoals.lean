import Mathlib
set_option warningAsError true
open Set

theorem m460_one_stage {H : Type*} [TopologicalSpace H]
    (K : Set H) (hK : IsCompact K) (C : ℕ → Set H)
    (hc : ∀ n, IsClosed (C n)) (ha : Antitone C)
    (h : K ∩ (⋂ n, C n) = ∅) :
    ∃ N, K ∩ C N = ∅ := by
  show_term bridge_search

theorem m460_common_tail {H : Type*} [TopologicalSpace H]
    (K : Set H) (hK : IsCompact K) (C : ℕ → Set H)
    (hc : ∀ n, IsClosed (C n)) (ha : Antitone C)
    (h : ∀ n, (K ∩ C n).Nonempty) :
    (K ∩ ⋂ n, C n).Nonempty := by
  show_term bridge_search

theorem m460_closed_label_recovery {X H : Type*}
    [TopologicalSpace X] [TopologicalSpace H] [CompactSpace H]
    (K : X → Set H) (G : Set (X × H))
    (hg : IsClosed G) (hmem : ∀ q x, (q,x) ∈ G ↔ x ∈ K q)
    (B : Set (X × H)) (hB : B ⊆ G) (r : X)
    (hr : r ∈ closure (Prod.fst '' B)) :
    ∃ y ∈ K r, y ∈ closure (Prod.snd '' B) := by
  show_term bridge_search

#print axioms m460_one_stage
#print axioms m460_common_tail
#print axioms m460_closed_label_recovery
