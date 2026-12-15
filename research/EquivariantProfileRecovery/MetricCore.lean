import Mathlib

namespace TwoLetterMetric

theorem calibrated_mul {G : Type*} [Group G] (N f : G → ℝ)
    (htriangle : ∀ a b, N (a * b) ≤ N a + N b)
    (hadd : ∀ a b, f (a * b) = f a + f b)
    (hlower : ∀ a, f a ≤ N a)
    (a b : G) (ha : N a = f a) (hb : N b = f b) :
    N (a * b) = N a + N b := by
  apply le_antisymm (htriangle a b)
  have h := hlower (a * b)
  rw [hadd a b, ← ha, ← hb] at h
  exact h

theorem calibrated_list {G : Type*} [Group G] (N f : G → ℝ)
    (htriangle : ∀ a b, N (a * b) ≤ N a + N b)
    (hadd : ∀ a b, f (a * b) = f a + f b)
    (hlower : ∀ a, f a ≤ N a)
    (hN1 : N 1 = 0) (hf1 : f 1 = 0)
    (l : List G) (hcal : ∀ a ∈ l, N a = f a) :
    N l.prod = f l.prod ∧ N l.prod = (l.map N).sum := by
  induction l with
  | nil => simp [hN1, hf1]
  | cons a l ih =>
    have ha : N a = f a := hcal a (by simp)
    have hrest : ∀ x ∈ l, N x = f x := by
      intro x hx
      exact hcal x (by simp [hx])
    obtain ⟨ht, hs⟩ := ih hrest
    have hm := calibrated_mul N f htriangle hadd hlower a l.prod ha ht
    constructor
    · rw [List.prod_cons, hm, hadd, ha, ht]
    · simp only [List.prod_cons, List.map_cons, List.sum_cons]
      rw [hm, hs]

theorem finite_tail_interval {X : Type*} [PseudoMetricSpace X] (p q x y : X) :
    |dist p q - dist x y| ≤ dist p x + dist q y := by
  have h1 := dist_triangle p x q
  have h2 := dist_triangle x y q
  have h3 := dist_triangle x p y
  have h4 := dist_triangle p q y
  rw [dist_comm y q] at h2
  rw [dist_comm x p] at h3
  rw [abs_le]
  constructor <;> linarith

theorem interleave {G : Type*} [Group G] (a b x y : G) :
    (a * b) * (b⁻¹ * x * b) * y = (a * x) * (b * y) := by group

theorem inverse_step {G : Type*} [Group G] (p a : G) :
    p⁻¹ * (p * a⁻¹ * p⁻¹) = (p * a)⁻¹ := by group

#print axioms calibrated_mul
#print axioms calibrated_list
#print axioms finite_tail_interval
#print axioms interleave
#print axioms inverse_step

end TwoLetterMetric
