open Set

theorem countable_closed_cover_interior {X I : Type*} [TopologicalSpace X]
    [BaireSpace X] [Nonempty X] [Countable I] (F : I → Set X)
    (hc : ∀ i, IsClosed (F i)) (hU : ⋃ i, F i = univ) :
    ∃ i, (interior (F i)).Nonempty := by
  show_term bridge_discover
