import Mathlib
open Set
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (p : X → Y) (hp : Continuous p) {K : Set X} (hK : IsCompact K) :
    IsClosed (p '' K) := by
  bridge_search
