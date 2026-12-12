open Set Filter Topology
theorem sync_cluster {X : Type} [TopologicalSpace X] [SeqCompactSpace X]
    (a b : ℕ → X) : ∃ x x' : X, ∃ m : ℕ → ℕ, StrictMono m ∧
    Tendsto (a ∘ m) atTop (𝓝 x) ∧ Tendsto (b ∘ m) atTop (𝓝 x') := by show_term bridge_search
#print axioms sync_cluster
