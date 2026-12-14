import Mathlib
open Set

-- CL-003. Refined cover is NOT required to determine the topology.
theorem discreteCarriers {X : Type*} [TopologicalSpace X] [RegularSpace X] [T1Space X]
    (P : Set (Set X)) (hcover : ⋃₀ P = univ)
    (hfinite : ∀ x : X, {C : Set X | C ∈ P ∧ x ∈ C}.Finite)
    (hcompact : ∀ C ∈ P, IsCompact C)
    (hmetric : ∀ C ∈ P, TopologicalSpace.MetrizableSpace C)
    (hdet : ∀ s : Set X, (∀ C ∈ P, IsClosed (Subtype.val ⁻¹' s : Set C)) → IsClosed s) :
    ∃ F : ℕ → Set (Set X),
      (⋃₀ (⋃ n, F n) = univ) ∧
      (∀ n C, C ∈ F n → IsClosed C ∧ ∃ D ∈ P, C ⊆ D) ∧
      (∀ n (x : X), ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ C D, C ∈ F n → D ∈ F n → (U ∩ C).Nonempty → (U ∩ D).Nonempty → C = D) := by
  show_term bridge_discover
#print axioms discreteCarriers
