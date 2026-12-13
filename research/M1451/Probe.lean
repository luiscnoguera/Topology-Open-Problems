import Mathlib
theorem finiteEndsComparison (n k : ℕ) (f : Fin n → Fin k)
    (hf : Function.Injective f) :
    Fintype.card (Fin n) ≤ Fintype.card (Fin k) := by
  show_term bridge_frontier [Fintype.card_le_of_injective]
#print axioms finiteEndsComparison
