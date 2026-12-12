open Set Filter Topology
theorem wrong_fiber_exclusion {X Y P : Type} {f : X → Y} {q : P → Y}
    {A : Set P} {x : X} {p : P} (z : Y) (he : q p = z) (hp : p ∉ A) :
    x ∈ f ⁻¹' (q '' Aᶜ) := by show_term bridge_search
#print axioms wrong_fiber_exclusion
