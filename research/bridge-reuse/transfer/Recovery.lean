open Set
theorem closedStrataRecovery {X : Type*} [TopologicalSpace X]
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n)) (cover : ⋃ n, C n = univ)
    (S : Set X) (hs : IsClosed S)
    (hm : ∀ n, TopologicalSpace.MetrizableSpace (C n)) : IsGδ S := by
  apply BridgeReuseBatch02.isGDelta_of_countably_closed_local_pieces C hC cover S
  intro n
  letI := hm n
  letI := TopologicalSpace.metrizableSpaceMetric (C n)
  exact (hs.preimage continuous_subtype_val).isGδ

#print axioms closedStrataRecovery
