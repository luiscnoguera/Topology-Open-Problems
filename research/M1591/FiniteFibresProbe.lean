import Mathlib
open Set
theorem finiteFamilyUnion {T : Type*} (N : ℕ → Set T) (I : Finset ℕ)
    (h : ∀ i ∈ I, (N i).Finite) : (⋃ i ∈ I, N i).Finite := by
  show_term bridge_discover
#print axioms finiteFamilyUnion

theorem compactClosedSelector {X : Type*} [TopologicalSpace X]
    (K S : Set X) (hK : IsCompact K) (hS : IsClosed S) (h : S ⊆ K) :
    IsCompact S := by
  show_term bridge_discover
#print axioms compactClosedSelector
