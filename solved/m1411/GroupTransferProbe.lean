import Mathlib
open Set Topology
theorem pullbackClosure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) (S : Set X) :
    closure S = f ⁻¹' closure (f '' S) := by
  bridge_discover
#print axioms pullbackClosure

theorem discreteSingletons {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, IsOpen ({x} : Set X)) : DiscreteTopology X := by
  bridge_discover
#print axioms discreteSingletons
