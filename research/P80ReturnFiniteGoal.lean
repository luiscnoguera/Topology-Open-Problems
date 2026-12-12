import Mathlib
open Set
example {X : Type*} [TopologicalSpace X] {I : Type*}
    (F : Finset I) (K : I → Set X) (h : ∀ i ∈ F, IsCompact (K i)) :
    IsCompact (⋃ i ∈ F, K i) := by
  bridge_search
