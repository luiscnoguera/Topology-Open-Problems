import Mathlib
open Set
example {X Y : Type} (p : X → Y) {A B : Set Y} :
    p ⁻¹' (A ∩ B) = p ⁻¹' A ∩ p ⁻¹' B := by
  bridge_search
