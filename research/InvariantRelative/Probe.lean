import Mathlib
open Set Filter Topology

theorem stopCompositionProbe {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (G : M × ℝ → M) (P : N → M × ℝ)
    (hG : Continuous G) (hP : Continuous P) : Continuous (G ∘ P) := by
  show_term bridge_discover
#print axioms stopCompositionProbe
