import Mathlib
open Set Topology
theorem orbitProbe {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (f : A → A) (r : X → A) (hf : Continuous f) (hr : Continuous r) :
    Continuous (f ∘ r) := by
  show_term bridge_discover
#print axioms orbitProbe
