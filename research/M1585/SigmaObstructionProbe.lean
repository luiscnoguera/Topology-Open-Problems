import Mathlib
open Set
theorem compactCoordinateBound (K : Set (ℕ → ℝ)) (hK : IsCompact K) (n : ℕ) :
    BddAbove ((fun x : ℕ → ℝ => x n) '' K) := by
  show_term bridge_discover
#print axioms compactCoordinateBound

theorem boundedCompactImage (K : Set ℝ) (hK : IsCompact K) : BddAbove K := by
  show_term bridge_discover
#print axioms boundedCompactImage
