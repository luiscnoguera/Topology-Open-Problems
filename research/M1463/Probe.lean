import Mathlib
open Set Topology
theorem pullbackBridge {X M ι : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (p : X → M) (hp : Continuous p) (B : ι → Set M) (hB : LocallyFinite B) :
    LocallyFinite (fun i => p ⁻¹' B i) := by
  show_term bridge_frontier [LocallyFinite.preimage_continuous]
#print axioms pullbackBridge
