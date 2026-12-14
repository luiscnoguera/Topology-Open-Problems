import Mathlib

namespace AdditiveCoverRecovery
open Set

theorem grouped_product {X Y : Type*}
    (U : ℕ → Set X) (V : ℕ → Set Y)
    (I J : ℕ → Set ℕ)
    (late : ∀ k j, j ∈ J k → k ≤ j)
    (x : X) (y : Y)
    (hx : ∃ K : ℕ, ∀ k ≥ K, ∃ j ∈ J k, x ∈ U j)
    (hy : ∃ N : ℕ, ∀ j ≥ N, ∃ i ∈ I j, y ∈ V i) :
    ∃ L : ℕ, ∀ k ≥ L, ∃ j ∈ J k, ∃ i ∈ I j,
      (x,y) ∈ U j ×ˢ V i := by
  obtain ⟨K,hK⟩ := hx
  obtain ⟨N,hN⟩ := hy
  refine ⟨max K N, ?_⟩
  intro k hk
  obtain ⟨j,hj,hxj⟩ := hK k (le_trans (le_max_left _ _) hk)
  have hnj : N ≤ j := le_trans (le_trans (le_max_right _ _) hk) (late k j hj)
  obtain ⟨i,hi,hyi⟩ := hN j hnj
  exact ⟨j,hj,i,hi,⟨hxj,hyi⟩⟩

theorem row_sync {X Y : Type*}
    (U : ℕ → Set X) (V : ℕ → Set Y) (q : ℕ → ℕ)
    (cofinal : ∀ k, ∃ N, ∀ n ≥ N, k ≤ q n)
    (x : X) (y : Y)
    (hx : ∃ K, ∀ k ≥ K, x ∈ U k)
    (hy : ∃ K, ∀ k ≥ K, y ∈ V k) :
    ∃ N, ∀ n ≥ N, (x,y) ∈ U (q n) ×ˢ V (q n) := by
  obtain ⟨A,hA⟩ := hx
  obtain ⟨B,hB⟩ := hy
  obtain ⟨N,hN⟩ := cofinal (max A B)
  refine ⟨N, ?_⟩
  intro n hn
  exact ⟨hA _ (le_trans (le_max_left _ _) (hN n hn)),
    hB _ (le_trans (le_max_right _ _) (hN n hn))⟩

theorem square_budget (a b k n : ℕ) (ha : a ≤ k) (hb : b ≤ k)
    (hn : k*k ≤ n) : a*b ≤ n :=
  le_trans (Nat.mul_le_mul ha hb) hn

theorem triple_budget (a k n : ℕ) (ha : a ≤ k) (hn : 3*k ≤ n) :
    3*a ≤ n := by omega

theorem triple_cofinal (k : ℕ) : ∀ n ≥ 3*k, k ≤ n/3 := by omega

theorem three_slots (a j : ℤ) (u v : ℝ)
    (hau : (a : ℝ) ≤ u) (hua : u < (a : ℝ) + 1)
    (hvu : v ≤ u + 1) (hjv : (j : ℝ) ≤ v)
    (huj : u ≤ (j : ℝ) + 1) : a-1 ≤ j ∧ j ≤ a+1 := by
  constructor
  · by_contra! h
    have hh : j+1 < a := by omega
    have hh' : (j : ℝ)+1 < (a : ℝ) := by exact_mod_cast hh
    linarith
  · by_contra! h
    have hh : a+2 ≤ j := by omega
    have hh' : (a : ℝ)+2 ≤ (j : ℝ) := by exact_mod_cast hh
    linarith

theorem slot_cases (a j : ℤ) (hl : a-1 ≤ j) (hr : j ≤ a+1) :
    j = a-1 ∨ j = a ∨ j = a+1 := by omega

#print axioms grouped_product
#print axioms row_sync
#print axioms square_budget
#print axioms triple_budget
#print axioms triple_cofinal
#print axioms three_slots
#print axioms slot_cases
end AdditiveCoverRecovery
