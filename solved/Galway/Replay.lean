import Mathlib.Topology.Separation.Hausdorff

open Set
theorem Galway.closedImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (s : Set X) (f : X → Y) (hc : IsCompact s) (hf : Continuous f) :
    IsClosed (f '' s) :=
  IsCompact.isClosed (IsCompact.image hc hf)

#print axioms Galway.closedImage
