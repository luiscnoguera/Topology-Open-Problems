open Set
theorem compactCover_image_patch_closed
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) {L C : Set X}
    (hL : IsCompact L) (hC : IsClosed C) :
    IsClosed (f '' (L ∩ C)) := by
  show_term bridge_discover
