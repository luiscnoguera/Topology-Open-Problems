open Set
set_option maxHeartbeats 800000

theorem coveredWitness {X I : Type} {S : Set X} {H E : I → Set X}
    (hcover : S ⊆ ⋃ i, H i) :
    S ∩ (⋂ i, E i) ⊆ ⋃ i, S ∩ H i ∩ E i := by
  show_term bridge_discover

#print axioms coveredWitness
