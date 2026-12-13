import Mathlib
namespace Five
open Set
-- Finite-coordinate test: a missed block forces equality with a finite trace_eq.
theorem trace_eq (x : Set ℕ) (a b : ℕ) (gap : ∀ k ∈ x, a ≤ k → b ≤ k) :
    ∀ k < b, k ∈ x ↔ k ∈ x ∩ Iio a := by
  intro k hk
  exact ⟨fun hx => ⟨hx, lt_of_not_ge (fun h => (not_le.mpr hk) (gap k hx h))⟩,
    fun hx => hx.1⟩

theorem block_zero (f : Set ℕ → Bool) (a b : ℕ)
    (dep : ∀ x y : Set ℕ, (∀ k < b, k ∈ x ↔ k ∈ y) → f x = f y)
    (small : ∀ y : Set ℕ, y ⊆ Iio a → f y = false)
    (x : Set ℕ) (gap : ∀ k ∈ x, a ≤ k → b ≤ k) : f x = false :=
  (dep x _ (trace_eq x a b gap)).trans (small _ inter_subset_right)

theorem diagonal {X : Type*} [MetricSpace X] (x : X) (s : ℕ → ℕ → X)
    (h : ∀ i, Filter.Tendsto (s i) Filter.atTop (nhds x)) :
    ∃ f : ℕ → ℕ, Filter.Tendsto (fun i => s i (f i)) Filter.atTop (nhds x) := by
  have he : ∀ i : ℕ, ∃ j, dist (s i j) x < 1 / ((i : ℝ) + 1) := by
    intro i
    obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp (h i) (1 / ((i : ℝ) + 1)) (by positivity)
    exact ⟨j,hj j le_rfl⟩
  choose f hf using he
  refine ⟨f, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => lt_trans (hf n) ?_⟩
  have hc : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact (div_lt_iff₀ hε).mp (by linarith)
#print axioms trace_eq
#print axioms block_zero
#print axioms diagonal
end Five
