import Mathlib
open Set Filter Topology

theorem disjointBranchLabel {A : Type*} (g₀ g₁ : A → A)
    (h : ∀ t, g₀ t ≠ g₁ t) (t : A) (a b : Bool)
    (he : (if a then g₁ t else g₀ t) = (if b then g₁ t else g₀ t)) :
    a = b := by
  cases a <;> cases b <;> simp at he ⊢
  · exact h t he
  · exact h t he.symm

theorem contractionFibreUnique (c d : ℝ) (hc : 0 ≤ c) (h : c < 1)
    (hd : 0 ≤ d) (hb : ∀ n : ℕ, d ≤ c ^ n) : d = 0 := by
  by_contra hne
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  have ht : Tendsto (fun n : ℕ => c ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc h
  have hev : ∀ᶠ n in Filter.atTop, c ^ n < d :=
    ht.eventually (gt_mem_nhds hp)
  obtain ⟨n, hn⟩ := hev.exists
  exact (not_lt_of_ge (hb n)) hn

theorem prefixProjectionDetermines {A : Type*} (f : A → A)
    (x y : ℕ → A) (hx : ∀ n, f (x (n+1)) = x n)
    (hy : ∀ n, f (y (n+1)) = y n) (k : ℕ)
    (he : x k = y k) : ∀ j ≤ k, x j = y j := by
  induction k with
  | zero =>
      intro j hj
      have h0 : j = 0 := Nat.eq_zero_of_le_zero hj
      simpa [h0] using he
  | succ k ih =>
      intro j hj
      by_cases h : j = k+1
      · simpa [h] using he
      · have hj' : j ≤ k := by omega
        have he' : x k = y k := by rw [← hx k, ← hy k, he]
        exact ih he' j hj'

#print axioms disjointBranchLabel
#print axioms contractionFibreUnique
#print axioms prefixProjectionDetermines
