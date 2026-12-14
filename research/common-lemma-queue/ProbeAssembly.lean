import Mathlib
open Set

-- Adding uncovered isolated points preserves every rank bound.
theorem residualBound {I : Type} (p : I → ℕ → ℕ) (f : I → ℕ)
    (E : Set ℕ) (h : ∀ i, ∃ b, ∀ n ∈ E, p i n ≤ b) :
    ∀ i, ∃ b, ∀ n ∈ E ∪ {n | ∀ j, p j n < f j}, p i n ≤ b := by
  show_term bridge_discover
#print axioms residualBound
