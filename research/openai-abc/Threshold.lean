import Mathlib

namespace OpenAIABCPilot

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  sum_eq : a + b = c
  coprime : Nat.Coprime a b

def rad (t : Triple) : ℕ := ∏ p ∈ (t.a * t.b * t.c).primeFactors, p

theorem one_le_rad (t : Triple) : 1 ≤ rad t := by
  have hp : 0 < rad t := by
    unfold rad
    exact Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
  exact hp

def tower : ℕ → ℕ → ℕ
  | 0, n => n
  | j + 1, n => 2 ^ tower j n

noncomputable def cutoff (ε : ℝ) : ℕ :=
  tower 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊))

theorem tower_pos (j n : ℕ) (hn : 0 < n) : 0 < tower j n := by
  cases j with
  | zero => exact hn
  | succ j =>
    change 0 < 2 ^ tower j n
    positivity

theorem one_le_cutoff (ε : ℝ) : 1 ≤ cutoff ε := by
  unfold cutoff
  exact tower_pos 6 _ (by positivity)

theorem max_to_mul {c s r : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (h : c ≤ max s r) : c ≤ s * r := by
  have hleft : s ≤ s * r := by
    simpa using mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ s)
  have hright : r ≤ s * r := by
    simpa using mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ r)
  exact h.trans (max_le hleft hright)

-- Appendix A, first numerical comparison before the scale construction.
theorem appendix_exponent_comparison {η N : ℝ} (hη : 0 < η)
    (hN : 1 + 1 / η ≤ N) : 1 / (1 + η) ≤ 1 - 1 / N := by
  have hdiv : (1 : ℝ) / η ≤ N - 1 := by linarith
  have hmul : (1 : ℝ) ≤ (N - 1) * η := (div_le_iff₀ hη).mp hdiv
  have hp : 0 < N := by
    have : 0 < (1 : ℝ) / η := by positivity
    linarith
  have heq : 1 - 1 / N = (N - 1) / N := by
    field_simp [ne_of_gt hp]
  rw [heq]
  apply (div_le_div_iff₀ (show 0 < 1 + η by linarith) hp).mpr
  nlinarith

/-- The numerical input supplied by the companion manuscript, not proved here. -/
def ThreeMarkedLineInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ t : Triple,
    (t.c : ℝ) ≤ max (cutoff ε : ℝ) ((rad t : ℝ) ^ (1 + ε))

def EffectiveMultiplier : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ t : Triple,
    (t.c : ℝ) ≤ (cutoff ε : ℝ) * (rad t : ℝ) ^ (1 + ε)

theorem multiplier_from_three_marked_line (input : ThreeMarkedLineInput) :
    EffectiveMultiplier := by
  intro ε hε t
  have hs : (1 : ℝ) ≤ (cutoff ε : ℝ) := by exact_mod_cast one_le_cutoff ε
  have hrad : (1 : ℝ) ≤ (rad t : ℝ) := by exact_mod_cast one_le_rad t
  have hr := Real.one_le_rpow hrad (show 0 ≤ 1 + ε by linarith)
  exact max_to_mul hs hr (input ε hε t)

-- Counterexample when the lower bound on the second factor is omitted.
theorem missing_lower_bound_control :
    ∃ c s r : ℝ, 1 ≤ s ∧ 0 < r ∧ c ≤ max s r ∧ ¬ c ≤ s * r := by
  refine ⟨2, 2, 1/2, ?_⟩
  norm_num [max_def]

#print axioms one_le_rad
#print axioms tower_pos
#print axioms one_le_cutoff
#print axioms max_to_mul
#print axioms appendix_exponent_comparison
#print axioms multiplier_from_three_marked_line
#print axioms missing_lower_bound_control

end OpenAIABCPilot
