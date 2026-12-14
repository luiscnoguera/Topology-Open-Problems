import Mathlib
open Set
theorem forbiddenCarrierOfEarlierIncidence {X I : Type*}
    (P : I → Set X) (x y : X) (inc used : Finset I)
    (hinc : ∀ i, i ∈ inc ↔ x ∈ P i)
    (hused : inc ⊆ used)
    (havoid : ∀ i ∈ used, y ∉ P i)
    (i : I) (hx : x ∈ P i) :
    y ∉ P i := by
  show_term bridge_discover
#print axioms forbiddenCarrierOfEarlierIncidence
