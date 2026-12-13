import Mathlib

namespace Selection
open Set

def patch (x y : ℕ → Bool) (a : ℕ) (k : ℕ) := if k < a then x k else y k

theorem block_capture (x y : ℕ → Bool) (a b : ℕ) (U : Set (ℕ → Bool))
    (test : ∀ z : ℕ → Bool, (∀ k < b, z k = patch x y a k) → z ∈ U)
    (gap : ∀ k, a ≤ k → k < b → x k = y k) : x ∈ U := by
  apply test
  intro k hk
  unfold patch
  split
  · rfl
  · exact gap k (by omega) hk

theorem infinite_disagreement (x y : ℕ → Bool) (D : Set ℕ)
    (hD : ∀ n, ∃ k ∈ D, n ≤ k)
    (a b : ℕ) (hx : ∀ k ∈ D, a ≤ k → x k = false)
    (hy : ∀ k ∈ D, b ≤ k → y k = true) :
    ∀ n, ∃ k, n ≤ k ∧ x k ≠ y k := by
  intro n
  obtain ⟨k,hk,hle⟩ := hD (max n (max a b))
  simp only [max_le_iff] at hle
  exact ⟨k,hle.1,by rw [hx k hk hle.2.1, hy k hk hle.2.2]; decide⟩

theorem escape (D : Set (ℕ → ℕ)) (h : ∀ g : ℕ → ℕ, ∃ f ∈ D, ∀ n, g n < f n)
    (s : ℕ → Finset ℕ) : ∃ f ∈ D, ∀ n, ∀ k ∈ s n, ¬ f n ≤ k := by
  obtain ⟨f,hf,hg⟩ := h (fun n => (s n).sup id)
  exact ⟨f,hf,fun n k hk => not_le.mpr (lt_of_le_of_lt
    (show k ≤ (s n).sup id from Finset.le_sup (f := id) hk) (hg n))⟩

theorem prefix_separation {I : Type*} (S : Finset I) (a : I → ℤ) (t : I → ℤ)
    (i : I) (hi : i ∈ S) (one : t i = 1)
    (others : ∀ j ∈ S, j ≠ i → t j = 0) :
    ∑ j ∈ S, a j * t j = a i := by
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => by rw [others j hj hji, mul_zero])]
  rw [one, mul_one]

theorem sum_gap {I : Type*} (S : Finset I) (a : I → ℤ) (x : I → ℕ → ℤ)
    (l r : ℕ) (gap : ∀ i ∈ S, ∀ n, l ≤ n → n < r → x i n = 0)
    (n : ℕ) (hl : l ≤ n) (hr : n < r) : ∑ i ∈ S, a i * x i n = 0 :=
  Finset.sum_eq_zero fun i hi => by rw [gap i hi n hl hr, mul_zero]

#print axioms block_capture
#print axioms infinite_disagreement
#print axioms escape
#print axioms prefix_separation
#print axioms sum_gap
end Selection
