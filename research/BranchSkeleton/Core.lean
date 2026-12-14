import Mathlib
open Function

theorem cycleIterateLE {A O : Type*} [Preorder O] (p : A → A) (w : A → O)
    (h : ∀ x, w (p x) ≤ w x) (x : A) (n : ℕ) :
    w (p^[n] x) ≤ w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (h _).trans ih

theorem cycleOrderEquality {A O : Type*} [PartialOrder O] (p : A → A) (w : A → O)
    (h : ∀ x, w (p x) ≤ w x) (x : A) (n : ℕ)
    (hcycle : p^[n+1] x = x) : w (p x) = w x := by
  apply le_antisymm (h x)
  have hh := cycleIterateLE p w h (p x) n
  rw [← Function.iterate_succ_apply, hcycle] at hh
  exact hh

theorem matchedOrderEquality {O : Type*} [PartialOrder O] {a b c : O}
    (h₁ : b ≤ a) (h₂ : c ≤ b) (h₃ : c = a) : b = a := by
  apply le_antisymm h₁
  rw [← h₃]
  exact h₂

#print axioms cycleIterateLE
#print axioms cycleOrderEquality
#print axioms matchedOrderEquality
