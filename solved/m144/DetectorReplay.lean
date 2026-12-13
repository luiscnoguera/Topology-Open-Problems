import Mathlib
open Set Topology

theorem finiteSubcoverBridge {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (U : ℕ → Set X)
    (hU : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i) :
    ∃ t : Finset ℕ, K ⊆ ⋃ i ∈ t, U i := by
  exact IsCompact.elim_finite_subcover hK U hU hc
#print axioms finiteSubcoverBridge
