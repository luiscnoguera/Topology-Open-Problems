import Mathlib
open Set
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) (hp : Continuous p) {K L : Set X}
    (hK : IsCompact K) (hL : IsCompact L) :
    IsCompact (p '' (K ∪ L)) := by
  bridge_search
