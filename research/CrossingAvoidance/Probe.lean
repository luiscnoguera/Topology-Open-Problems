import Mathlib
open Set Topology
theorem avoidanceProbe {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) {K : Set B} (hK : IsClosed K) :
    IsClosed (f ⁻¹' K) := by
  show_term bridge_discover
#print axioms avoidanceProbe
