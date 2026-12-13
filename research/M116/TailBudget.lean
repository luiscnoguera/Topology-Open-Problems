import Mathlib
namespace TailBudget

theorem delayedIncrement (s H : ℝ) (hs : s ≤ H) :
    0 ≤ min (s + 1) H - s ∧ min (s + 1) H - s ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr (le_min (by linarith) hs)
  · have h := min_le_left (s + 1) H
    linarith

theorem splitTailBudget (g s p q k : ℝ)
    (hg : 8 ≤ g) (hk : k ≤ g / 2) (hs : s ≤ k)
    (hpq : g ≤ s + p + q) : 2 ≤ p ∨ 2 ≤ q := by
  by_contra! h
  linarith [h.1,h.2]

theorem firstCrossing (u : ℕ → ℝ) (h0 : u 0 = 0)
    (hstep : ∀ n, u (n+1) - u n ≤ 1)
    (hex : ∃ n, 1 ≤ u n) :
    ∃ n, 1 ≤ u n ∧ u n ≤ 2 := by
  classical
  let m := Nat.find hex
  have hm : 1 ≤ u m := Nat.find_spec hex
  have hpos : m ≠ 0 := by
    intro h
    rw [h,h0] at hm
    norm_num at hm
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hprev : ¬ 1 ≤ u n := Nat.find_min hex (by change n < m; rw [hn]; exact Nat.lt_succ_self n)
  have hstep' := hstep n
  have he : m = n+1 := hn
  rw [← he] at hstep'
  exact ⟨m,hm,by linarith [lt_of_not_ge hprev]⟩

theorem recoverDominant (g k W d : ℝ) (hd : 0 < d)
    (hg : g < 2*k+2) (hW : k*d/2 ≤ W) :
    g ≤ 8 + 4*W/d := by
  have h : (2*k)*d ≤ 4*W := by nlinarith
  have h' : 2*k ≤ 4*W/d := (le_div_iff₀ hd).2 h
  linarith
end TailBudget

#print axioms TailBudget.delayedIncrement
#print axioms TailBudget.splitTailBudget
#print axioms TailBudget.firstCrossing
#print axioms TailBudget.recoverDominant


namespace TailBudget

def anchoredTruncation {α : ℕ → Type*} (x b : ∀ i, α i) (n : ℕ) :
    ∀ i, α i := fun i => if i < n then x i else b i

theorem anchoredTerm {α : ℕ → Type*} (w : ℕ → (∀ i, α i) → ℝ)
    (φ : ∀ i, α i → ℝ) (x b : ∀ i, α i) (n i : ℕ)
    (hw : ∀ i x y, (∀ j < i, x j = y j) → w i x = w i y)
    (hb : ∀ i, φ i (b i) = 0) :
    w i (anchoredTruncation x b n) * φ i (anchoredTruncation x b n i) =
    if i < n then w i x * φ i (x i) else 0 := by
  by_cases hi : i < n
  · have he : w i (anchoredTruncation x b n) = w i x :=
      hw i _ _ (fun j hj => by simp [anchoredTruncation, lt_trans hj hi])
    simp [hi,he,anchoredTruncation]
  · simp [anchoredTruncation,hi,hb]

theorem anchoredSeries {α : ℕ → Type*} (w : ℕ → (∀ i, α i) → ℝ)
    (φ : ∀ i, α i → ℝ) (x b : ∀ i, α i) (n : ℕ)
    (hw : ∀ i x y, (∀ j < i, x j = y j) → w i x = w i y)
    (hb : ∀ i, φ i (b i) = 0) :
    (∑' i, w i (anchoredTruncation x b n) * φ i (anchoredTruncation x b n i)) =
    ∑ i ∈ Finset.range n, w i x * φ i (x i) := by
  classical
  rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by
    have hn : ¬ i < n := fun h => hi (Finset.mem_range.mpr h)
    rw [anchoredTerm w φ x b n i hw hb, if_neg hn])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [anchoredTerm w φ x b n i hw hb, if_pos (Finset.mem_range.mp hi)]

end TailBudget

#print axioms TailBudget.anchoredTerm
#print axioms TailBudget.anchoredSeries
