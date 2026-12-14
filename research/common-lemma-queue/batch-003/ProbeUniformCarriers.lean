import Mathlib
open Set
theorem uniformCarriers {X : Type*} [TopologicalSpace X] [T3Space X]
    (P : Set (Set X)) (hcover : ⋃₀ P = univ)
    (hfinite : ∀ x : X, {C ∈ P | x ∈ C}.Finite)
    (hcompact : ∀ C ∈ P, IsCompact C)
    (hmetric : ∀ C ∈ P, TopologicalSpace.MetrizableSpace C)
    (hdet : ∀ s : Set X, (∀ C ∈ P, IsClosed (Subtype.val ⁻¹' s : Set C)) → IsClosed s) :
    ∃ c : X → Set X, (∀ x, c x ∈ P ∧ x ∈ c x) ∧
      ∀ K : Set X, IsCompact K → (c '' K).Finite := by
  show_term bridge_discover
#print axioms uniformCarriers
