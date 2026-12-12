open Set Filter Topology

theorem collar_from_neighborhood {X : Type} [TopologicalSpace X] [RegularSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : U ∈ 𝓝ˢ K) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ U := by show_term bridge_search

#print axioms collar_from_neighborhood
