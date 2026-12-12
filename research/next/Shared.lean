open Set
theorem separatedTails {X : Type*} [TopologicalSpace X]
    (A B U D : Set X) (_hU : IsOpen U) (hD : IsClosed D)
    (hp : closure A ⊆ U) (ht : B ⊆ D) (hd : Disjoint U D) :
    Disjoint (closure A) (closure B) := by
  show_term bridge_frontier [Disjoint.mono, closure_minimal]

#print axioms separatedTails
