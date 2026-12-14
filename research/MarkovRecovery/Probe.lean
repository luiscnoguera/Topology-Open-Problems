import Mathlib
open Set Topology
theorem gridProbe {A B : Type*} (f : A → B) (H C : Set A)
    (h : H ⊆ C) : f '' H ⊆ f '' C := by
  show_term bridge_discover
#print axioms gridProbe
