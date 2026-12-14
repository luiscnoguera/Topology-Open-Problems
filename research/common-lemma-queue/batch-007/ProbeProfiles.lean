import Mathlib
open Set
theorem profileEq {X : Type*} (C : Set (Set X)) (x y : X)
    (hxy : ∀ A ∈ C, x ∈ A → y ∈ A)
    (hyx : ∀ A ∈ C, y ∈ A → x ∈ A) :
    ∀ A ∈ C, x ∈ A ↔ y ∈ A := by
  show_term bridge_discover
#print axioms profileEq
