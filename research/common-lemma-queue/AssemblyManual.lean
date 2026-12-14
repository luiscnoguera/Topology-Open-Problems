import Mathlib
open Set
theorem residualBoundManual {I : Type} (p : I → ℕ → ℕ) (f : I → ℕ)
    (E : Set ℕ) (h : ∀ i, ∃ b, ∀ n ∈ E, p i n ≤ b) :
    ∀ i, ∃ b, ∀ n ∈ E ∪ {n | ∀ j, p j n < f j}, p i n ≤ b := by
  intro i
  obtain ⟨b, hb⟩ := h i
  refine ⟨max b (f i), ?_⟩
  intro n hn
  rcases hn with hn | hn
  · exact le_trans (hb n hn) (le_max_left _ _)
  · exact le_trans (Nat.le_of_lt (hn i)) (le_max_right _ _)
#print axioms residualBoundManual
