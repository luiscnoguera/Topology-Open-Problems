open Set Filter Topology
theorem pair_exclusion {X Y P : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] {f : X → Y} {q : P → Y} {A : Set P}
    (hf : Continuous f) (ho : IsOpenMap q) (hA : IsClosed A)
    {x : X} {p : P} (he : q p = f x) (hp : p ∉ A) :
    IsOpen (f ⁻¹' (q '' Aᶜ)) ∧ x ∈ f ⁻¹' (q '' Aᶜ) := by show_term bridge_search
#print axioms pair_exclusion
