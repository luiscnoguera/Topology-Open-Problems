import Mathlib

namespace AsplundGridRecovery

theorem different_coordinate {a b : ℕ → Bool} (h : a ≠ b) :
    ∃ j, a j ≠ b j := by
  classical
  by_contra hn
  apply h
  funext j
  by_contra hj
  exact hn ⟨j, hj⟩

theorem recovered_patterns_injective {X : Type*}
    (ev : X → ℕ → ℝ) (recover : (ℕ → Bool) → X)
    (h : ∀ a j, ev (recover a) j = if a j then 1 else 0) :
    Function.Injective recover := by
  intro a b hab
  by_contra hn
  obtain ⟨j, hj⟩ := different_coordinate hn
  have he := congrArg (fun x => ev x j) hab
  change ev (recover a) j = ev (recover b) j at he
  rw [h a j, h b j] at he
  cases ha : a j <;> cases hb : b j <;> simp_all

theorem recovered_patterns_separated {X : Type*}
    (ev : X → ℕ → ℝ) (recover : (ℕ → Bool) → X)
    (dist : X → X → ℝ) (M : ℝ)
    (h : ∀ a j, ev (recover a) j = if a j then 1 else 0)
    (bound : ∀ x y j, |ev x j - ev y j| ≤ dist x y * M)
    {a b : ℕ → Bool} (hab : a ≠ b) :
    1 ≤ dist (recover a) (recover b) * M := by
  obtain ⟨j, hj⟩ := different_coordinate hab
  have he := bound (recover a) (recover b) j
  rw [h a j, h b j] at he
  cases ha : a j <;> cases hb : b j <;> simp_all

theorem product_factor_equivariant {X Y F : Type*} [Mul F]
    (q : X → Y) (g : F) (x : X) (t : F) :
    (q x, g * t) = (Prod.map q id (x, g * t)) := by
  rfl

#print axioms different_coordinate
#print axioms recovered_patterns_injective
#print axioms recovered_patterns_separated
#print axioms product_factor_equivariant

end AsplundGridRecovery
