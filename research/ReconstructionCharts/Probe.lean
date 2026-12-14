import Mathlib
open Set Topology
theorem chartProbe {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) {K : Set A} (hK : IsCompact K) :
    IsCompact (f '' K) := by
  show_term bridge_discover
#print axioms chartProbe
