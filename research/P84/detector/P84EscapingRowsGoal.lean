-- Independent detector input: exact escaping-row selection, not an answer theorem.
open Set Filter Topology
example {Y : Type*} [TopologicalSpace Y] [FrechetUrysohnSpace Y]
    {y : Y} (z : ℕ → Y) (R : ℕ → Set Y)
    (hz : Tendsto z atTop (𝓝 y))
    (hrow : ∀ n, z n ∈ closure (R n))
    (havoid : ∀ n, y ∉ closure (R n)) :
    ∃ (u : ℕ → Y) (k : ℕ → ℕ),
      Tendsto u atTop (𝓝 y) ∧ Tendsto k atTop atTop ∧
      ∀ n, u n ∈ R (k n) := by
  show_term bridge_discover
