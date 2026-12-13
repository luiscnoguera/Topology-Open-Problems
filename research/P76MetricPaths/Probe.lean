-- Run from the independent detector checkout, pinned to 16f177ae.
-- The required compact transport has only the hypotheses of the retract proof.
open Set
theorem compactRetractImage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (r : A → B) (K : Set A) (hK : IsCompact K) (hr : Continuous r) :
    IsCompact (r '' K) := by
  show_term bridge_discover

#print axioms compactRetractImage
