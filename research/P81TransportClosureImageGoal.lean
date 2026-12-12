import Mathlib
open Set
example {X Y : Type} [TopologicalSpace Y] (p : X → Y) {U K : Set X}
    (h : U ⊆ K) (hK : IsClosed (p '' K)) :
    closure (p '' U) ⊆ p '' K := by
  bridge_search
