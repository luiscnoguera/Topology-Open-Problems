import Mathlib
open Set

-- The search term does not use openness of U. Check the stronger statement.
theorem separatedTails {X : Type*} [TopologicalSpace X]
    (A B U D : Set X) (hD : IsClosed D)
    (hp : closure A ⊆ U) (ht : B ⊆ D) (hd : Disjoint U D) :
    Disjoint (closure A) (closure B) :=
  Disjoint.mono hp (closure_minimal ht hD) hd
#print axioms separatedTails
