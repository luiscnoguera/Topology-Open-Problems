open Set Filter Topology
theorem wrong_subsequence {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (u : ℕ → Y) (m k : ℕ → ℕ) (hm : StrictMono m) (hk : StrictMono k)
    (a b : Y) (ha : Tendsto (u ∘ m) atTop (𝓝 a))
    (hb : Tendsto (u ∘ k) atTop (𝓝 b)) : a = b := by show_term bridge_search
#print axioms wrong_subsequence
