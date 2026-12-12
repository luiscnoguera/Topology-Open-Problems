open Set Filter Topology
theorem pair_limit {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (a b : ℕ → X) (g : ℕ → Y)
    (m : ℕ → ℕ) (hm : StrictMono m) (x x' : X) (y : Y)
    (hg : Tendsto g atTop (𝓝 y))
    (ha : Tendsto (a ∘ m) atTop (𝓝 x)) (hb : Tendsto (b ∘ m) atTop (𝓝 x'))
    (he : ∀ n, f (a n) = g n ∧ f (b n) = g n) :
    f x = y ∧ f x' = y := by show_term bridge_search
#print axioms pair_limit
