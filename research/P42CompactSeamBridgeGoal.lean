open Set Filter Topology

theorem compact_seam_collar {X : Type} [TopologicalSpace X] [RegularSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ U := by show_term bridge_search

theorem normal_locally_finite_shrink {X I : Type} [TopologicalSpace X] [NormalSpace X]
    {U : I → Set X} (ho : ∀ i, IsOpen (U i)) (hlf : LocallyFinite U) (hc : ⋃ i, U i = univ) :
    ∃ V : I → Set X, iUnion V = univ ∧ (∀ i, IsOpen (V i)) ∧ ∀ i, closure (V i) ⊆ U i :=
  by show_term bridge_search

#print axioms compact_seam_collar
#print axioms normal_locally_finite_shrink
