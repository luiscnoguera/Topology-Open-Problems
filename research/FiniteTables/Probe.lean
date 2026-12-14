import Mathlib
open Set Filter Topology
theorem passTableEntry {X : Type*} [MetricSpace X] {S : Set X} (hs : IsClosed S)
    {u : ℕ → X} {x : X} (h : Tendsto u atTop (𝓝 x)) (he : ∀ᶠ n in atTop, u n ∈ S) :
    x ∈ S := by
  show_term bridge_discover
#print axioms passTableEntry
