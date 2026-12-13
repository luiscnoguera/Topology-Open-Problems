import Mathlib
open Set
theorem traceIntersectionBridge {I : Type*} (p : Filter I) [Filter.NeBot p]
    {A : Set I} (hA : A ∈ p) : A.Nonempty := by
  show_term bridge_frontier [Filter.nonempty_of_mem]
#print axioms traceIntersectionBridge
