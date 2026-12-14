import Mathlib
open Set Topology
theorem foldProbe {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A → B} {g : B → C} (hf : Continuous f) (hg : Continuous g) :
    Continuous (g ∘ f) := by
  show_term bridge_discover
#print axioms foldProbe
