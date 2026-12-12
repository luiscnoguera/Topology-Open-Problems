open Set Filter Topology
theorem exclusion_image_open {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P]
    {q : P → Y} {A : Set P} (ho : IsOpenMap q) (hA : IsClosed A) :
    IsOpen (q '' Aᶜ) := by show_term bridge_search
#print axioms exclusion_image_open
