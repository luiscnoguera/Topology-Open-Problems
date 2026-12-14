import Mathlib
open Set
theorem uniformCodeThreshold (N n m : ℕ) (code : ℕ → ℕ → ℕ)
    (hrow : N ≤ n) (hcode : ∀ a b, a ≤ code a b) :
    N ≤ code n m := by
  show_term bridge_discover
#print axioms uniformCodeThreshold
