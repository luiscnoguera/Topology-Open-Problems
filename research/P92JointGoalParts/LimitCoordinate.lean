open Set Filter Topology
theorem limit_coordinate {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (a : ℕ → X) (g : ℕ → Y)
    (m : ℕ → ℕ) (hm : StrictMono m) (x : X) (y : Y)
    (hg : Tendsto g atTop (𝓝 y)) (ha : Tendsto (a ∘ m) atTop (𝓝 x))
    (he : f ∘ (a ∘ m) = g ∘ m) : f x = y := by show_term bridge_search
#print axioms limit_coordinate
