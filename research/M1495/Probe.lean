import Mathlib
open Set
theorem finiteExceptionRestriction {D : Type*}
    (A B : Set D) (hA : A.Finite) (h : B ⊆ A) : B.Finite := by
  show_term bridge_discover
#print axioms finiteExceptionRestriction
