import Mathlib
theorem oppositeColorConflict {Y : Type*}
    (target : Y → Bool) (f : ℕ → Y → Bool)
    (y : Y) (b : Bool) (n N : ℕ)
    (hcolor : target y = !b)
    (hclosed : ∀ k ≥ n, f k y = b)
    (hevent : ∀ k ≥ N, f k y = target y) :
    False := by
  show_term bridge_discover
#print axioms oppositeColorConflict
