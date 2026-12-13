import Mathlib
theorem finiteEndBridge {E I : Type*} [Finite I] (f : E → I)
    (hf : Function.Injective f) : Finite E := by
  show_term bridge_frontier [Finite.of_injective]
#print axioms finiteEndBridge
