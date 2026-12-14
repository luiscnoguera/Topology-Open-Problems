import Mathlib
open Set Topology
theorem arcLiftProbe {A B : Type*} (f : B → A) (s : A → B)
    (h : Function.LeftInverse f s) : Function.Injective s := by
  show_term bridge_discover
#print axioms arcLiftProbe
