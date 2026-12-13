import Mathlib
open Set
theorem finiteExceptionRestriction {D : Type*}
    (A B : Set D) (hA : A.Finite) (h : B ⊆ A) : B.Finite := by
  exact Finite.subset hA h
#print axioms finiteExceptionRestriction
