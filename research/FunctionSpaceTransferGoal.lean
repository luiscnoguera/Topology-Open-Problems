import Mathlib
open Set
example {X : Type*} [TopologicalSpace X] {K L S : Set X}
    (hK : IsCompact K) (hL : IsCompact L) (hS : IsClosed S) :
    IsCompact ((K ∪ L) ∩ S) := by
  bridge_search
