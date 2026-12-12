open Set Filter Topology
theorem open_descent {X Y P : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] {f : X → Y} {q : P → Y} {A : Set P}
    (hf : Continuous f) (ho : IsOpenMap q) (hA : IsClosed A) :
    IsOpen (f ⁻¹' (q '' Aᶜ)) := by show_term bridge_search
#print axioms open_descent
