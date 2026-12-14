import Mathlib
open Set

-- A common missing construction in an ambient cardinal-gap model.
-- This is a diagnostic stronger local statement, NOT the relative-consistency claim.
theorem rankFrontier (I : Type) (hcard : Cardinal.mk I = Cardinal.aleph 1)
    (hgap : Cardinal.mk (Set ℕ) < Cardinal.mk (Set I))
    (hroom : Cardinal.mk I < Cardinal.mk (Set ℕ)) :
    ∃ p : I → ℕ → ℕ,
      (∀ i k, ∃ n, k ≤ p i n) ∧
      (∀ i j, i ≠ j → ∃ k, ∀ n, ¬ (k ≤ p i n ∧ k ≤ p j n)) ∧
      (∀ f : I → ℕ, ∃ E : Set ℕ,
        (∀ i, ∃ b, ∀ n ∈ E, p i n ≤ b) ∧
        (∀ i, ∃ n ∈ E, f i ≤ p i n)) := by
  show_term bridge_discover
#print axioms rankFrontier
