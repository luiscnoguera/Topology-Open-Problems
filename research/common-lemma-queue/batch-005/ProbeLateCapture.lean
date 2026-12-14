import Mathlib
open Set
theorem lateCapture {X : Type*} (U : ℕ → ℕ → Set X)
    (E : ℕ → Set X) (F : Finset X)
    (N : ℕ) (hgood : ∀ n ≥ N, ∀ x ∈ F, x ∉ E n)
    (A : ℕ → ℕ → Set X)
    (hinc : ∀ n j, A n j \ E n ⊆ U n j)
    (hhit : ∀ M : ℕ, ∃ n ≥ M, ∃ j, (↑F : Set X) ⊆ A n j) :
    ∃ n j, (↑F : Set X) ⊆ U n j := by
  show_term bridge_discover
#print axioms lateCapture
