open Set Filter Topology
theorem slice_image_compact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {T : Set X} (hT : IsCompact T)
    (hf : Continuous f) : IsCompact (f '' T) := by show_term bridge_search
#print axioms slice_image_compact
theorem slice_image_closed_from_compact {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {S : Set Y} (hS : IsCompact S) : IsClosed S := by show_term bridge_search
#print axioms slice_image_closed_from_compact
theorem synchronized_limit_unique {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (u : ℕ → Y) (a y : Y) (ha : Tendsto u atTop (𝓝 a))
    (hy : Tendsto u atTop (𝓝 y)) : a = y := by show_term bridge_search
#print axioms synchronized_limit_unique
