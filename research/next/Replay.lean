import Mathlib
open Set
theorem returnImage {X Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] {f : X → Y} {g : Y → Z} {A : Set X} {K : Set Y}
    (hk : IsCompact K) (hc : IsClosed (f '' A)) (hs : f '' A ⊆ K)
    (hg : ContinuousOn g K) : IsClosed (g '' (f '' A)) := by
  exact IsCompact.isClosed
      (IsCompact.image_of_continuousOn (IsCompact.of_isClosed_subset hk hc hs)
        (ContinuousOn.mono hg hs))
#print axioms returnImage

theorem patchUnion {X Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [T2Space W] {f : X → Y} {g : Y → Z} {q : Z → W}
    {A : Set X} {K : Set Y} {B : Set Z}
    (hk : IsCompact K) (hc : IsClosed (f '' A)) (hs : f '' A ⊆ K)
    (hg : ContinuousOn g K) (hb : IsCompact B) (hq : Continuous q) :
    IsClosed (q '' ((g '' (f '' A)) ∪ B)) := by
  exact IsCompact.isClosed
      (IsCompact.image
        (IsCompact.union
          (IsCompact.image_of_continuousOn (IsCompact.of_isClosed_subset hk hc hs)
            (ContinuousOn.mono hg hs))
          hb)
        hq)
#print axioms patchUnion

theorem sampleProduct {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {A : Set X} {B : Set Y} {p : X × Y → Z}
    (ha : A.Finite) (hb : IsCompact B) (hp : Continuous p) :
    IsClosed (p '' (A ×ˢ B)) := by
  exact IsCompact.isClosed (IsCompact.image (IsCompact.prod (Finite.isCompact ha) hb) hp)
#print axioms sampleProduct
