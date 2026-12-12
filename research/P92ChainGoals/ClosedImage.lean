open Set Filter Topology
theorem closed_image_from_closed {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {T : Set X}
    (hT : IsClosed T) (hf : Continuous f) : IsClosed (f '' T) := by show_term bridge_search
#print axioms closed_image_from_closed
