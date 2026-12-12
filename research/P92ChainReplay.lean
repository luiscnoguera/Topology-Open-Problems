import Mathlib
open Set Filter Topology
theorem closed_image_from_closed {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {T : Set X}
    (hT : IsClosed T) (hf : Continuous f) : IsClosed (f '' T) :=
  IsCompact.isClosed (IsCompact.image (IsClosed.isCompact hT) hf)
#print axioms closed_image_from_closed
