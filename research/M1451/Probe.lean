import Mathlib
theorem finiteEndBridge {E I J : Type*} (f : E → I) (g : I → J)
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  show_term bridge_frontier [Function.Injective.comp]
#print axioms finiteEndBridge
