open Set Filter Topology
theorem exclusion_window {X Y : Type} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] [T1Space Y] (f : X → Y) (hf : Continuous f)
    (y z : Y) (hne : y ≠ z) :
    ∃ U : Set X, IsOpen U ∧ f ⁻¹' {y} ⊆ U ∧
      Disjoint (closure U) (f ⁻¹' {z}) := by show_term bridge_search
#print axioms exclusion_window
