import Mathlib
open Set
theorem uniqueCarriers {X M : Type*} [TopologicalSpace X] [T3Space X]
    [TopologicalSpace M] [SecondCountableTopology M]
    (hsep : ∀ (F : Set X), IsClosed F → ∀ x ∉ F,
      ∃ f : X → ℝ, Continuous f ∧ f x = 0 ∧ ∀ y ∈ F, f y = 1)
    (n : ℕ) (hn : 0 < n) (p : M → Set X)
    (hcover : ⋃ m, p m = univ)
    (hvalues : ∀ m, (p m).Nonempty ∧ (p m).Finite ∧ (p m).ncard ≤ n)
    (husc : ∀ O : Set X, IsOpen O → IsOpen {m | p m ⊆ O})
    (U : Set X) (hU : U = {x | ∀ a b, x ∈ p a → x ∈ p b → p a = p b}) :
    ∃ f : U → (ℕ → ℝ), Continuous f ∧
      (∀ x i, 0 ≤ f x i ∧ f x i ≤ 1) ∧
      ∀ x y : U, f x = f y → ∀ a b, x.val ∈ p a → y.val ∈ p b → p a = p b := by
  show_term bridge_discover
#print axioms uniqueCarriers
