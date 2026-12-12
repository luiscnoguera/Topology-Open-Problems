open Set
set_option maxHeartbeats 800000
example {X Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] {f : X → Y} {g : Y → Z} {A : Set X} {K : Set Y}
    (hk : IsCompact K) (hs : f '' A ⊆ K) (hg : ContinuousOn g K) :
    IsClosed (g '' (f '' A)) := by
  bridge_frontier []
