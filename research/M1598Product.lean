import Mathlib

open Set Function

namespace M1598

theorem iterate_product {X Y : Type*} (f : X → X) (g : Y → Y)
    (n : ℕ) (p : X × Y) :
    ((fun q : X × Y => (f q.1, g q.2))^[n]) p =
      ((f^[n]) p.1, (g^[n]) p.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem half_iterate (n : ℕ) (x : ℝ) :
    ((fun t : ℝ => t / 2)^[n]) x = (1 / 2 : ℝ)^n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    ring

theorem half_fixed {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ((fun t : ℝ => t / 2)^[n]) x = x ↔ x = 0 := by
  have hb : ∀ k : ℕ, (1 / 2 : ℝ)^k ≤ 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      linarith
  have hp : (1 / 2 : ℝ)^n < 1 := by
    cases n with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      linarith [hb k]
  rw [half_iterate]
  constructor
  · intro h
    have hz : ((1 / 2 : ℝ)^n - 1) * x = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (ne_of_lt hp))
  · rintro rfl
    simp

theorem fixed_suspension {X : Type*} (f : X → X) {n : ℕ}
    (hn : 0 < n) (p : X × ℝ) :
    ((fun q : X × ℝ => (f q.1, q.2 / 2))^[n]) p = p ↔
      (f^[n]) p.1 = p.1 ∧ p.2 = 0 := by
  rw [iterate_product f (fun t : ℝ => t / 2) n p]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, (half_fixed hn p.2).mp (congrArg Prod.snd h)⟩
  · intro h
    exact Prod.ext h.1 ((half_fixed hn p.2).mpr h.2)

theorem isolated_suspension {X : Type*} [TopologicalSpace X]
    (f : X → X) (p : X) {n : ℕ} (hn : 0 < n)
    (U : Set X) (hu : IsOpen U) (hp : p ∈ U)
    (h : ∀ x ∈ U, (f^[n]) x = x → x = p) :
    ∃ V : Set (X × ℝ), IsOpen V ∧ (p,0) ∈ V ∧
      ∀ x ∈ V, ((fun q : X × ℝ => (f q.1, q.2 / 2))^[n]) x = x → x = (p,0) := by
  refine ⟨U ×ˢ univ, hu.prod isOpen_univ, ⟨hp, mem_univ _⟩, ?_⟩
  intro x hx hfix
  have hh := (fixed_suspension f hn x).mp hfix
  exact Prod.ext (h x.1 hx.1 hh.1) hh.2

end M1598

#print axioms M1598.iterate_product
#print axioms M1598.half_iterate
#print axioms M1598.half_fixed
#print axioms M1598.fixed_suspension
#print axioms M1598.isolated_suspension
