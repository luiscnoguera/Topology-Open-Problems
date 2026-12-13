import Mathlib
open Set
theorem avoidanceDisjoint {X : Type*} (A B : Set X)
    (h : Disjoint A B) (x : X) (hx : x ∈ A) : x ∉ B := by
  exact Disjoint.not_mem_of_mem_left h hx
#print axioms avoidanceDisjoint
