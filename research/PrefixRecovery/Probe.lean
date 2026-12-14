import Mathlib
open Set Topology
theorem prefixProbe {A B : Type*} (f : A → B) (g : B → A)
    (h : Function.LeftInverse g f) : Function.Injective f := by
  show_term bridge_discover
#print axioms prefixProbe
