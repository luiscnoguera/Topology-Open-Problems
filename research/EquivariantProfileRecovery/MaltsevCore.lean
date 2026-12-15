import Mathlib

namespace MaltsevParity

variable {X : Type*} (m : X → X → X → X)
  (hr : ∀ x y, m x y y = x) (hl : ∀ x y, m y y x = x)
  (ha : ∀ x y z s t, m (m x y z) s t = m x y (m z s t))

include ha in
theorem recovered_assoc (a x y z : X) :
    m (m x a y) a z = m x a (m y a z) := ha x a y a z

include hl hr in
theorem recovered_units (a x : X) :
    m a a x = x ∧ m x a a = x := ⟨hl x a, hr x a⟩

include ha hl hr in
theorem recovered_inverses (a x : X) :
    m x a (m a x a) = a ∧ m (m a x a) a x = a := by
  constructor
  · rw [← ha x a a x a, hr, hl]
  · rw [ha a x a a x, hl, hr]

include ha hl hr in
theorem recovered_ternary (a x y z : X) :
    m (m x a (m a y a)) a z = m x y z := by
  rw [← ha x a a y a, hr, ha x y a a z, hl]

theorem translated_difference {G : Type*} [Group G] (x y a : G) :
    (x * a⁻¹) * (y * a⁻¹)⁻¹ = (x * y⁻¹ * a) * a⁻¹ := by group

theorem involution_pair {G : Type*} [Group G] (x : G) :
    x * x⁻¹ = 1 := by group

theorem parity_two_steps {G : Type*} [Group G] (p x y : G) :
    (p * x) * y⁻¹ = p * (x * y⁻¹) ∧
    (p * x⁻¹) * y = p * (x⁻¹ * y) := ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩

theorem parity_cancel (a b c : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor b c) = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem distinct_edge_no_small {L : Type*} [LinearOrder L]
    (P Q T : L → Bool) (u v x t : L)
    (hu : P u = true) (hv : Q v = true)
    (hP : ∀ a, a < u → P a = false)
    (hQ : ∀ a, a < v → Q a = false)
    (hT : ∀ a, a < t → T a = false)
    (hrel : ∀ a, Bool.xor (Bool.xor (P a) (Q a)) (decide (a = x)) = T a)
    (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x) :
    t ≤ u ∧ t ≤ v ∧ t ≤ x := by
  have hm : t ≤ u ∧ t ≤ v := by
    rcases lt_or_gt_of_ne huv with huv' | hvu'
    · have ht : t ≤ u := by
        by_contra h
        have hlt : u < t := lt_of_not_ge h
        have he := hrel u
        simp [hu, hQ u huv', hux, hT u hlt, Bool.xor] at he
      exact ⟨ht, ht.trans huv'.le⟩
    · have ht : t ≤ v := by
        by_contra h
        have hlt : v < t := lt_of_not_ge h
        have he := hrel v
        simp [hP v hvu', hv, hvx, hT v hlt, Bool.xor] at he
      exact ⟨ht.trans hvu'.le, ht⟩
  refine ⟨hm.1, hm.2, ?_⟩
  by_contra h
  have hlt : x < t := lt_of_not_ge h
  have he := hrel x
  simp [hP x (hlt.trans_le hm.1), hQ x (hlt.trans_le hm.2),
    hT x hlt, Bool.xor] at he

#print axioms parity_cancel
#print axioms distinct_edge_no_small
#print axioms recovered_assoc
#print axioms recovered_units
#print axioms recovered_inverses
#print axioms recovered_ternary
#print axioms translated_difference
#print axioms involution_pair
#print axioms parity_two_steps

end MaltsevParity
