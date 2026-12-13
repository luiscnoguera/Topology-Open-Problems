import Mathlib
open Set
theorem avoidanceDisjoint {X : Type*} (A B : Set X)
    (h : Disjoint A B) (x : X) (hx : x ∈ A) : x ∉ B := by
  show_term bridge_discover
#print axioms avoidanceDisjoint
