import Mathlib
open Set
theorem laterBlock {X : Type*} (N : X → Set X) (E : ℕ → Set X)
    (h : ∀ n m, m < n → ∀ x ∈ E n, ∀ y ∈ E m, x ∉ N y)
    (m n : ℕ) (hmn : m < n) (x y : X) (hx : x ∈ E n) (hy : y ∈ E m) :
    x ∉ N y := by
  show_term bridge_discover
#print axioms laterBlock
