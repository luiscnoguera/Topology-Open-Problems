open Set
theorem projectionTrace {I Z : Type*} [TopologicalSpace I] [TopologicalSpace Z]
    [T2Space Z] {B : Set (I × Z)} (hB : IsCompact B) :
    IsClosed (Prod.snd '' B) := by
  show_term bridge_discover

theorem closedCarrierTrace {X : Type*} [TopologicalSpace X] [T2Space X]
    {K D : Set X} (hK : IsCompact K) (hD : IsClosed D) :
    IsClosed (K ∩ D) := by
  show_term bridge_discover

theorem meshFragment {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [T2Space Y] {f : M → Y} {L : Set M} (hf : Continuous f) (hL : IsCompact L) :
    IsClosed (f '' L) := by
  show_term bridge_discover
