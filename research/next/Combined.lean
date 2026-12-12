-- Compatibility test using the six legacy targets without changing their statements.
open Set Filter Topology
namespace BridgeGoalChainReplay

theorem compact_image_isClosed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {A : Set X} (hA : IsCompact A) (hf : Continuous f) :
    IsClosed (f '' A) := by show_term bridge_both

theorem seam_closed {X I : Type} [TopologicalSpace X] {A : I → Set X}
    (h : LocallyFinite A) : IsClosed (⋃ i, closure (A i)) := by show_term bridge_both

theorem compact_composite_image_isClosed {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {f : X → Y} {g : Y → Z} {A : Set X}
    (hA : IsCompact A) (hf : Continuous f) (hg : Continuous g) :
    IsClosed ((g ∘ f) '' A) := by show_term bridge_both

theorem nested_connection {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} {A : Set X} (h : IsConnected A)
    (hf : Continuous f) (hg : Continuous g) :
    IsConnected (g '' (f '' A)) := by show_term bridge_both

theorem closed_product_of_compact_images {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {g : X → Y} {A B : Set X}
    (hA : IsCompact A) (hB : IsCompact B) (hf : Continuous f) (hg : Continuous g) :
    IsClosed ((f '' A) ×ˢ (g '' B)) := by show_term bridge_both

theorem both_images {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f g : X → Y} {A : Set X} (hA : IsCompact A)
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed (f '' A) ∧ IsClosed (g '' A) := by show_term bridge_both

#print axioms compact_image_isClosed
#print axioms seam_closed
#print axioms compact_composite_image_isClosed
#print axioms nested_connection
#print axioms closed_product_of_compact_images
#print axioms both_images

end BridgeGoalChainReplay
