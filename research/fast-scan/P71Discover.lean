open Set Filter Topology
theorem localCompactnessBridge {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] (p : X) : ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 p := by
  show_term bridge_discover
#print axioms localCompactnessBridge
