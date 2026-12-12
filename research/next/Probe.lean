open Set
set_option maxHeartbeats 800000
theorem returnImage {X Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] {f : X → Y} {g : Y → Z} {A : Set X} {K : Set Y}
    (hk : IsCompact K) (hc : IsClosed (f '' A)) (hs : f '' A ⊆ K)
    (hg : ContinuousOn g K) : IsClosed (g '' (f '' A)) := by
  show_term bridge_frontier []
#print axioms returnImage

theorem patchUnion {X Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [T2Space W] {f : X → Y} {g : Y → Z} {q : Z → W}
    {A : Set X} {K : Set Y} {B : Set Z}
    (hk : IsCompact K) (hc : IsClosed (f '' A)) (hs : f '' A ⊆ K)
    (hg : ContinuousOn g K) (hb : IsCompact B) (hq : Continuous q) :
    IsClosed (q '' ((g '' (f '' A)) ∪ B)) := by
  show_term bridge_frontier []
#print axioms patchUnion
