-- Input for the separate detector checkout at 16f177aeb6c95e46960547de080a3ec3c0bcb098.
-- Only hypotheses from the proof; no answer lemma provided.
open Set
theorem upperOpenProbe {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (q : X → B) (hc : IsClosedMap q) (U : Set X) (hu : IsOpen U) :
    IsOpen ((q '' Uᶜ)ᶜ) := by
  show_term bridge_discover

theorem compactCutProbe {X : Type*} [TopologicalSpace X]
    (K D : Set X) (hk : IsCompact K) (hd : IsClosed D) :
    IsCompact (K ∩ D) := by
  show_term bridge_discover

#print axioms upperOpenProbe
#print axioms compactCutProbe
