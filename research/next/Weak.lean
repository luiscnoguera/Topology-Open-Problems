open Set
example {X : Type*} [TopologicalSpace X]
    (A B U D : Set X) (_hU : IsOpen U) (hD : IsClosed D)
    (_ha : A ⊆ U) (ht : B ⊆ D) (hd : Disjoint U D) :
    Disjoint (closure A) (closure B) := by
  bridge_frontier [Disjoint.mono, closure_minimal]
