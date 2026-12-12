import Mathlib
open Set
example {X : Type} [TopologicalSpace X] {A B : Set X}
    (h : A ⊆ B) (hB : IsClosed B) : closure A ⊆ B := by
  bridge_search
