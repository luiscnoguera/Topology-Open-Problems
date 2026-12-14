import Mathlib
open Set
theorem markerLevelForcing {X : Type*}
    (W : ℕ → Set (X × X)) (a : ℕ → X) (V : Set X)
    (j k n : ℕ) (hmark : (a k, a k) ∉ W j)
    (hprefix : ∀ i < n, a i ∈ V)
    (hcap : ∀ p : X × X, p.1 ∈ V → p.2 ∈ V → p ∈ W j) :
    n ≤ k := by
  show_term bridge_discover
#print axioms markerLevelForcing
