import Mathlib
open Set Filter Topology
theorem stopCompositionProbe {M : Type*} [TopologicalSpace M]
    (G : M × ℝ → M) (k : M × ℝ → M × ℝ)
    (hG : Continuous G) (hk : Continuous k) : Continuous (G ∘ k) := by
  show_term bridge_discover
#print axioms stopCompositionProbe
