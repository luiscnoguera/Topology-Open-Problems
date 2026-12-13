open Set
theorem keepPair {X : Type} [TopologicalSpace X] (a b : X) (U V : Set X)
    (hu : IsOpen U) (hv : IsOpen V) (ha : a ∈ U) (hb : b ∈ V)
    (C : ℕ → Set X) (shrink : ∀ W, IsOpen W → a ∈ W → b ∈ W → ∃ n, C n ⊆ W) :
    ∃ n, C n ⊆ U ∪ V := by show_term bridge_discover
theorem trapped {X : Type} {x y : X} (ne : x ≠ y) [TopologicalSpace X] [T1Space X]
    (s : ℕ → Set X) (hy : ∀ n, y ∈ s n)
    (base : ∀ U, IsOpen U → x ∈ U → ∃ n, s n ⊆ U) : False := by show_term bridge_discover
