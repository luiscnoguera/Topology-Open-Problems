import Mathlib
open Set
example {X Y : Type*} (r : X → Y) {K S : Set X} (x : X)
    (h : r '' K ⊆ r '' S) (hx : r x ∈ r '' K) : r x ∈ r '' S := by
  bridge_search
