import Mathlib
open Set
theorem exceptionalClosed {X : Type*} [TopologicalSpace X] [T1Space X]
    (hk : ∀ s : Set X, (∀ K : Set X, IsCompact K → IsClosed (Subtype.val ⁻¹' s : Set K)) → IsClosed s)
    (B : Set X) (hf : ∀ K : Set X, IsCompact K → (B ∩ K).Finite)
    (A : Set X) (hA : A ⊆ B) : IsClosed A := by
  show_term bridge_discover
#print axioms exceptionalClosed
