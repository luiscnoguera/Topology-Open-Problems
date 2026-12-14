import Mathlib
open Set Filter Topology
theorem passClosedTest {X : Type*} [MetricSpace X] {S : Set X} (hs : IsClosed S)
    {u : ℕ → X} {x : X} (h : Tendsto u atTop (𝓝 x)) (he : ∀ᶠ n in atTop, u n ∈ S) :
    x ∈ S := by
  exact IsClosed.mem_of_frequently_of_tendsto hs (Eventually.frequently he) h
#print axioms passClosedTest

theorem recoverParameter {X : Type*} [MetricSpace X] {K : Set X}
    (hc : IsCompact K) (C : ℕ → Set X) (closed : ∀ i, IsClosed (C i))
    (tests : ∀ n : ℕ, ∃ x ∈ K, ∀ i ≤ n, x ∈ C i) :
    ∃ x ∈ K, ∀ i, x ∈ C i := by
  choose u hu ht using tests
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hc.tendsto_subseq hu
  refine ⟨x, hx, fun i => passClosedTest (closed i) hlim ?_⟩
  filter_upwards [eventually_ge_atTop i] with n hn
  exact ht (φ n) i (hn.trans (hφ.id_le n))

#print axioms recoverParameter

-- The coefficient in degree q of a twisted commutation relation.
theorem detectPhase {X G : Type*} [AddCommGroup G] [DecidableEq G] (act : G → X → X)
    (f : X → ℂ) (χ : G → ℂ) :
    (∀ q : G, ∀ g : G, ∀ x : X,
      (if g - q = 0 then f (act q x) else 0) =
      χ q * (if g = q then f x else 0)) ↔
    ∀ q x, f (act q x) = χ q * f x := by
  constructor
  · intro h q x
    simpa using h q q x
  · intro h q g x
    by_cases e : g = q
    · simp [e, h]
    · simp [sub_eq_zero, e]

#print axioms detectPhase
