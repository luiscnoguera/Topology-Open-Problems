import Mathlib
open Set
example {X Y : Type*} (r : X → Y) {K S : Set X}
    (h : r '' K ⊆ r '' S) : K ⊆ r ⁻¹' (r '' S) := by
  bridge_search
