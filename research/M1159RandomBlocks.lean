import Mathlib

open scoped BigOperators

namespace RandomBlocks

/-- The algebraic second moment after the off-diagonal correlations vanish. -/
theorem diagonal_second_moment {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (c : I → I → ℝ)
    (hdiag : ∀ i, c i i = 1)
    (hoff : ∀ i j, i ≠ j → c i j = 0) :
    (∑ i, ∑ j, a i * a j * c i j) = ∑ i, (a i)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, a i * a j * c i j) =
        a i * a i * c i i := by
          apply Finset.sum_eq_single i
          · intro j _ hj
            rw [hoff i j (Ne.symm hj), mul_zero]
          · simp
    _ = (a i)^2 := by rw [hdiag, mul_one, pow_two]

/-- Normalized variance bound, given bounded sample values. -/
theorem normalized_variance {I : Type*} [Fintype I] [Nonempty I]
    (a : I → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) :
    (∑ i, (a i)^2) / (Fintype.card I : ℝ)^2 ≤
      M^2 / (Fintype.card I : ℝ) := by
  have hn : (0 : ℝ) < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ i, (a i)^2) ≤ (Fintype.card I : ℝ) * M^2 := by
    calc
      (∑ i, (a i)^2) ≤ ∑ _i : I, M^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hh := abs_le.mp (ha i)
        nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith [hh.1] : 0 ≤ M + a i)]
      _ = _ := by simp
  calc
    (∑ i, (a i)^2) / (Fintype.card I : ℝ)^2 ≤
        ((Fintype.card I : ℝ) * M^2) / (Fintype.card I : ℝ)^2 :=
      div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = M^2 / (Fintype.card I : ℝ) := by
      field_simp
      ring

/-- A single signed witness evaluates to one on every normalized block. -/
theorem sign_witness {I : Type*} [Fintype I] [Nonempty I]
    (s : I → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∑ i, s i * s i) / (Fintype.card I : ℝ) = 1 := by
  have h : (∑ i, s i * s i) = (Fintype.card I : ℝ) := by
    calc
      (∑ i, s i * s i) = ∑ _i : I, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hs i with h | h <;> rw [h] <;> norm_num
      _ = _ := by simp
  rw [h]
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact div_self hn

/-- Uniform boundedness of the tests upgrades dense convergence, in epsilon form. -/
theorem recover_all {X : Type*} (D : Set X) (dist : X → X → ℝ)
    (u : ℕ → X → ℝ)
    (hd : ∀ x : X, ∀ ε > 0, ∃ y ∈ D, dist x y < ε)
    (hlip : ∀ n x y, |u n x - u n y| ≤ dist x y)
    (hnull : ∀ y ∈ D, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n y| < ε) :
    ∀ x : X, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n x| < ε := by
  intro x ε hε
  obtain ⟨y,hy,hxy⟩ := hd x (ε/2) (by linarith)
  obtain ⟨N,hN⟩ := hnull y hy (ε/2) (by linarith)
  refine ⟨N,?_⟩
  intro n hn
  calc
    |u n x| = |(u n x - u n y) + u n y| := by ring_nf
    _ ≤ |u n x - u n y| + |u n y| := abs_add_le _ _
    _ < ε := by linarith [hlip n x y, hN n hn]

end RandomBlocks
#print axioms RandomBlocks.diagonal_second_moment
#print axioms RandomBlocks.normalized_variance
#print axioms RandomBlocks.sign_witness
#print axioms RandomBlocks.recover_all
