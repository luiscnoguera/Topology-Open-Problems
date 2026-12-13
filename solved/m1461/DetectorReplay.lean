import Mathlib
open Set
theorem traceIntersectionBridge {I : Type*} {A B : Set I} (hA : A.Nonempty) (hAB : A ⊆ B) : B.Nonempty := by
  exact hA.mono hAB
#print axioms traceIntersectionBridge
