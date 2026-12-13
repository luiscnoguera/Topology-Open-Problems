import Mathlib
open Set
theorem traceIntersectionBridge {I : Type*} {A B : Set I} (hA : A.Nonempty) (hAB : A ⊆ B) : B.Nonempty := by
  show_term bridge_frontier [Set.Nonempty.mono]
#print axioms traceIntersectionBridge
