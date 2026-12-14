import Mathlib
open Set Filter Topology

theorem recoverParameter {X : Type*} [MetricSpace X] {K : Set X}
    (hc : IsCompact K) (C : ℕ → Set X) (closed : ∀ i, IsClosed (C i))
    (tests : ∀ n : ℕ, ∃ x ∈ K, ∀ i ≤ n, x ∈ C i) :
    ∃ x ∈ K, ∀ i, x ∈ C i := by
  choose u hu ht using tests
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hc.tendsto_subseq hu
  refine ⟨x, hx, fun i => (closed i).mem_of_tendsto hlim ?_⟩
  filter_upwards [eventually_ge_atTop i] with n hn
  exact ht (φ n) i (hn.trans (hφ.id_le n))

#print axioms recoverParameter
