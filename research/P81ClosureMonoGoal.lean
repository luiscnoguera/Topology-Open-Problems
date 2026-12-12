import Mathlib
open Set
example {X : Type} [TopologicalSpace X] {A B : Set X}
    (h : A ⊆ B) : closure A ⊆ closure B := by
  bridge_search
