-- Separate detector checkout, pinned to 16f177aeb6c95e46960547de080a3ec3c0bcb098.
-- Inputs only; no search has been executed.
open Set

theorem direct_compact_cut_probe {X : Type*} [TopologicalSpace X]
    (A V : Set X) (hA : IsCompact A) (hV : IsClosed V) :
    IsCompact (A ∩ V) := by
  show_term bridge_discover

theorem direct_mask_intersection_probe {X : Type*}
    (A C D V R G : Set X) (hc : A ⊆ C) (hd : A ⊆ D)
    (hV : V ∩ C ⊆ G) (hR : R ∩ D ⊆ G) :
    A ⊆ C ∩ D ∧ (V ∪ R) ∩ (C ∩ D) ⊆ G := by
  show_term bridge_discover

#print axioms direct_compact_cut_probe
#print axioms direct_mask_intersection_probe
