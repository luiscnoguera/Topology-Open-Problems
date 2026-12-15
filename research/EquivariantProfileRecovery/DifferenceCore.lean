import Mathlib

namespace ElementaryDifference

theorem compose_difference {G : Type*} [Group G] (x y z : G) :
    (x * y⁻¹) * (y * z⁻¹) = x * z⁻¹ := by group

theorem right_transport {G : Type*} [Group G] (x y a : G) :
    (x * a) * (y * a)⁻¹ = x * y⁻¹ := by group

theorem left_transport {G : Type*} [Group G] (x y a : G) :
    (a * x) * (a * y)⁻¹ = a * (x * y⁻¹) * a⁻¹ := by group

theorem cancel_signed_pair {A : Type*} [AddCommGroup A] (p n x : A) :
    (p + x) - (n + x) = p - n := by abel

theorem degree_two_defect {R : Type*} [Ring R] (a b : R) :
    (1 + a) * (1 + b) - (1 + b) * (1 + a) = a * b - b * a := by
  noncomm_ring

private theorem sum_le_length (l : List ℕ) (h : ∀ a ∈ l, a ≤ 1) :
    l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, b ≤ 1 := by
      intro b hb
      exact h b (by simp [hb])
    have hi := ih ht
    simp only [List.sum_cons, List.length_cons]
    omega

theorem no_missing_factor (l : List ℕ) (h : ∀ a ∈ l, a ≤ 1)
    (hs : l.sum = l.length) : ∀ a ∈ l, a = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, b ≤ 1 := by
      intro b hb
      exact h b (by simp [hb])
    have hi := sum_le_length l ht
    simp only [List.sum_cons, List.length_cons] at hs
    have ha1 : a = 1 := by omega
    have hsum : l.sum = l.length := by omega
    intro b hb
    rcases List.mem_cons.mp hb with he | he
    · simpa [he] using ha1
    · exact ih ht hsum b he

theorem nonzero_syllable_product (l : List ℤ)
    (h : ∀ a ∈ l, a ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, b ≠ 0 := by
      intro b hb
      exact h b (by simp [hb])
    simpa only [List.prod_cons] using mul_ne_zero ha (ih ht)

#print axioms compose_difference
#print axioms right_transport
#print axioms left_transport
#print axioms cancel_signed_pair
#print axioms degree_two_defect
#print axioms no_missing_factor
#print axioms nonzero_syllable_product
end ElementaryDifference
