import Mathlib
open Set Filter Topology
namespace SliceGuidedTerms
theorem slice_image_compact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {T : Set X} (hT : IsCompact T)
    (hf : Continuous f) : IsCompact (f '' T) := by
  exact IsCompact.image hT hf
theorem slice_image_closed_from_compact {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {S : Set Y} (hS : IsCompact S) : IsClosed S := by
  exact IsCompact.isClosed hS
#print axioms slice_image_compact
#print axioms slice_image_closed_from_compact
end SliceGuidedTerms
