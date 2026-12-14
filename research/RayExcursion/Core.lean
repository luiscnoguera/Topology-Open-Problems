import Mathlib

theorem excursionSpacing {X : Type*} [MetricSpace X] (f : ℝ → X)
    (δ ε s t : ℝ)
    (hmod : dist s t < δ → dist (f s) (f t) < ε)
    (hsep : ε ≤ dist (f s) (f t)) : δ ≤ dist s t := by
  by_contra! h
  exact (not_lt_of_ge hsep) (hmod h)

theorem excursionBudget (t : ℕ → ℝ) (δ : ℝ)
    (h : ∀ i, δ ≤ t (i+1) - t i) (n : ℕ) :
    (n : ℝ) * δ ≤ t n - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n
    push_cast
    nlinarith

theorem excursionPrefixBound (s : ℕ → ℝ) (T : ℝ) (N : ℕ)
    (h : ∀ k, s k ≤ T → k < N) : T < s N := by
  exact lt_of_not_ge (fun he => (Nat.lt_irrefl N) (h N he))

#print axioms excursionSpacing
#print axioms excursionBudget
#print axioms excursionPrefixBound
