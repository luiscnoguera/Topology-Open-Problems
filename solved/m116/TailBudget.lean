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
