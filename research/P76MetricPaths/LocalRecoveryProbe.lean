-- Separate detector checkout: 16f177aeb6c95e46960547de080a3ec3c0bcb098.
-- Not executed in this session. The goals do not supply the desired conclusions.
open Set
theorem saturated_image_probe {X B : Type*} (q : X → B)
    (hs : Function.Surjective q) (V : Set B) :
    q '' (q ⁻¹' V) = V := by
  show_term bridge_discover

theorem cut_closed_probe {X : Type*} [TopologicalSpace X]
    (A G : Set X) (ha : IsClosed A) (hg : IsOpen G) :
    IsClosed (A \ G) := by
  show_term bridge_discover

theorem cut_compact_probe {X : Type*} [TopologicalSpace X]
    (K D : Set X) (hk : IsCompact K) (hd : IsClosed D) :
    IsCompact (K ∩ D) := by
  show_term bridge_discover

#print axioms saturated_image_probe
#print axioms cut_closed_probe
#print axioms cut_compact_probe
