import Mathlib
open Set

-- Diagnostic local goal in a cardinal-gap model; not a formal consistency claim.
theorem rankRegularFrontier (I : Type) (hcard : Cardinal.mk I = Cardinal.aleph 1)
    (hgap : Cardinal.mk (Set ℕ) < Cardinal.mk (Set I))
    (hroom : Cardinal.mk I < Cardinal.mk (Set ℕ)) :
    ∃ p : I → ℕ → ℕ,
      (∀ i k, ∃ n, k ≤ p i n) ∧
      (∀ i j, i ≠ j → ∀ k, 1 ≤ k → ∃ l, 1 ≤ l ∧
        ∀ n, ¬ (k ≤ p i n ∧ l ≤ p j n)) ∧
      (∀ f : I → ℕ, ∃ E : Set ℕ,
        (∀ i, ∃ b, ∀ n ∈ E, p i n ≤ b) ∧
        (∀ i, ∃ n ∈ E, f i ≤ p i n)) := by
  show_term bridge_discover
#print axioms rankRegularFrontier
