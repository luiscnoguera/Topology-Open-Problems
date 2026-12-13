import Mathlib
open Set Topology

theorem finiteSubcoverBridge {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (U : ℕ → Set X)
    (hU : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i) :
    ∃ t : Finset ℕ, K ⊆ ⋃ i ∈ t, U i := by
  show_term bridge_frontier [IsCompact.elim_finite_subcover]
#print axioms finiteSubcoverBridge
