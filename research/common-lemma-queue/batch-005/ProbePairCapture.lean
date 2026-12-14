import Mathlib
open Set
theorem pairCapture {X : Type*} (A B E : Set X)
    (hinc : A \ E ⊆ B) (x : X) (hx : x ∈ A) (he : x ∉ E) :
    x ∈ B := by
  show_term bridge_discover
#print axioms pairCapture
