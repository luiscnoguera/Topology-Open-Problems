open Set

theorem compact_lift_closed_residue {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K U : Set X} {f : X → Y}
    (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f) :
    IsClosed (f '' (K \ U)) := by
  show_term bridge_discover
