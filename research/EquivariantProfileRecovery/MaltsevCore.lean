import Mathlib

namespace MaltsevParity

variable {X : Type*} (m : X → X → X → X)
  (hr : ∀ x y, m x y y = x) (hl : ∀ x y, m y y x = x)
  (ha : ∀ x y z s t, m (m x y z) s t = m x y (m z s t))

theorem recovered_assoc (a x y z : X) :
    m (m x a y) a z = m x a (m y a z) := ha x a y a z

theorem recovered_units (a x : X) :
    m a a x = x ∧ m x a a = x := ⟨hl x a, hr x a⟩

theorem recovered_inverses (a x : X) :
    m x a (m a x a) = a ∧ m (m a x a) a x = a := by
  constructor
  · rw [← ha x a a x a, hr, hr]
  · rw [ha a x a a x, hl, hr]

theorem recovered_ternary (a x y z : X) :
    m (m x a (m a y a)) a z = m x y z := by
  rw [← ha x a a y a, hr, ha x y a a z, hl]

theorem translated_difference {G : Type*} [Group G] (x y a : G) :
    (x * a⁻¹) * (y * a⁻¹)⁻¹ = (x * y⁻¹ * a) * a⁻¹ := by group

theorem involution_pair {G : Type*} [Group G] (x : G) :
    x * x⁻¹ = 1 := mul_inv_cancel x

theorem parity_two_steps {G : Type*} [Group G] (p x y : G) :
    (p * x) * y⁻¹ = p * (x * y⁻¹) ∧
    (p * x⁻¹) * y = p * (x⁻¹ * y) := ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩

#print axioms recovered_assoc
#print axioms recovered_units
#print axioms recovered_inverses
#print axioms recovered_ternary
#print axioms translated_difference
#print axioms involution_pair
#print axioms parity_two_steps

end MaltsevParity
