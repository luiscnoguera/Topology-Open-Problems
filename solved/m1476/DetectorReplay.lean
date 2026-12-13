import Mathlib
open Topology
theorem transportComposition {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Y) (g : Y → Z)
    (hf : IsEmbedding f) (hg : IsEmbedding g) :
    IsEmbedding (g ∘ f) := by
  exact IsEmbedding.comp hg hf
#print axioms transportComposition
