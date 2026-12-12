open Set Filter Topology
theorem closed_slice_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {T : Set X} (hT : IsCompact T)
    (hf : Continuous f) : IsClosed (f '' T) := by show_term bridge_search
#print axioms closed_slice_image
theorem slice_trace_cluster {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {T : Set X} (hT : IsSeqCompact T)
    (hf : Continuous f) (h : ℕ → X) (hh : ∀ n, h n ∈ T)
    (y : Y) (hg : Tendsto (f ∘ h) atTop (𝓝 y)) :
    ∃ x ∈ T ∩ f ⁻¹' {y}, ∃ m : ℕ → ℕ, StrictMono m ∧
      Tendsto (h ∘ m) atTop (𝓝 x) := by show_term bridge_search
