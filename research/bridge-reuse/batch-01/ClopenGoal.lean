open Set

theorem clopen_code_coordinates {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set X) (hU : ∀ i, IsClopen (U i)) :
    Continuous (fun x i => (U i).boolIndicator x) := by
  show_term bridge_discover
