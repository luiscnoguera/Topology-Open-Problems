open Set
theorem sameRelation {X I : Type} [TopologicalSpace X] (s : Set I) (hs : s.Countable)
    (F : I → Set X) (hf : ∀ i ∈ s, IsLindelof (F i)) :
    IsLindelof (⋃ i ∈ s, F i) := by show_term bridge_discover
