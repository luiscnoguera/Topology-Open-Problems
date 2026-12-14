import Mathlib
open Set Topology
theorem excursionProbe {A B : Type*} [LinearOrder A] [Preorder B]
    {f : A → B} (hf : StrictMono f) : Function.Injective f := by
  show_term bridge_discover
#print axioms excursionProbe
