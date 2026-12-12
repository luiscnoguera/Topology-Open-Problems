open Set Filter Topology
theorem wrong_fiber_limit {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (g : ℕ → Y) (m k : ℕ → ℕ) (hm : StrictMono m) (hk : StrictMono k)
    (y z : Y) (hy : Tendsto (g ∘ m) atTop (𝓝 y))
    (hz : Tendsto (g ∘ k) atTop (𝓝 z)) : y = z := by show_term bridge_search
#print axioms wrong_fiber_limit
