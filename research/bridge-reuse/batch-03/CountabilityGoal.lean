theorem bridge_injective_countable {X I : Type*} [Countable I]
    (i : X → I) (hi : Function.Injective i) : Countable X := by
  show_term bridge_discover
