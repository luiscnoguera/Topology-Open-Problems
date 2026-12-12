open Set Filter Topology
theorem same_sequence_unique {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (u : ℕ → Y) (a y : Y) (ha : Tendsto u atTop (𝓝 a))
    (hy : Tendsto u atTop (𝓝 y)) : a = y := by show_term bridge_search
#print axioms same_sequence_unique
