import Mathlib
open Set
theorem countableLayerUnion {X : Type*} (N : ℕ → Set X)
    (h : ∀ n, (N n).Countable) : (⋃ n, N n).Countable := by
  show_term bridge_discover
#print axioms countableLayerUnion

theorem countableLayerSubset {X : Type*} (A B : Set X)
    (h : B.Countable) (hs : A ⊆ B) : A.Countable := by
  show_term bridge_discover
#print axioms countableLayerSubset
