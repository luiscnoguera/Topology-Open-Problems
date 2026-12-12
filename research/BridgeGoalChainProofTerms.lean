import Mathlib

-- Replay the explicit output without the detector or its tactic.
open Set Filter Topology
namespace BridgeGoalChainProofTerms

theorem compact_image_isClosed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {A : Set X} (hA : IsCompact A) (hf : Continuous f) :
    IsClosed (f '' A) :=
  IsCompact.isClosed (IsCompact.image hA hf)

theorem seam_closed {X I : Type} [TopologicalSpace X] {A : I → Set X}
    (h : LocallyFinite A) : IsClosed (⋃ i, closure (A i)) :=
  LocallyFinite.isClosed_iUnion (LocallyFinite.closure h) fun _ => isClosed_closure

theorem compact_composite_image_isClosed {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {f : X → Y} {g : Y → Z} {A : Set X}
    (hA : IsCompact A) (hf : Continuous f) (hg : Continuous g) :
    IsClosed ((g ∘ f) '' A) :=
  IsCompact.isClosed (IsCompact.image hA (Continuous.comp hg hf))

theorem nested_connection {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} {A : Set X} (h : IsConnected A)
    (hf : Continuous f) (hg : Continuous g) :
    IsConnected (g '' (f '' A)) :=
  IsConnected.image (IsConnected.image h f (Continuous.continuousOn hf)) g
    (Continuous.continuousOn hg)

theorem closed_product_of_compact_images {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {g : X → Y} {A B : Set X}
    (hA : IsCompact A) (hB : IsCompact B) (hf : Continuous f) (hg : Continuous g) :
    IsClosed ((f '' A) ×ˢ (g '' B)) :=
  IsClosed.prod (IsCompact.isClosed (IsCompact.image hA hf))
    (IsCompact.isClosed (IsCompact.image hB hg))

theorem both_images {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f g : X → Y} {A : Set X} (hA : IsCompact A)
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed (f '' A) ∧ IsClosed (g '' A) :=
  ⟨IsCompact.isClosed (IsCompact.image hA hf), IsCompact.isClosed (IsCompact.image hA hg)⟩

#print axioms compact_image_isClosed
#print axioms seam_closed
#print axioms compact_composite_image_isClosed
#print axioms nested_connection
#print axioms closed_product_of_compact_images
#print axioms both_images

end BridgeGoalChainProofTerms
