import Mathlib
open Set
def weakTheta (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
    ∃ R : ℕ → Set (Set X),
      (∀ n U, U ∈ R n → IsOpen U ∧ ∃ W ∈ C, U ⊆ W) ∧
      ∀ x : X, ∃ n, {U ∈ R n | x ∈ U}.Nonempty ∧ {U ∈ R n | x ∈ U}.Finite

theorem residualBlocks {X : Type*} [TopologicalSpace X] [T1Space X]
    (ht : weakTheta X) (N : X → Set X) (hN : ∀ x, IsOpen (N x) ∧ x ∈ N x) :
    ∃ V : X → Set X, (∀ x, IsOpen (V x) ∧ x ∈ V x ∧ V x ⊆ N x) ∧
      ∀ F : Set X, IsClosed F → F.Nonempty →
        ∃ E : ℕ → Finset X, (E 0).Nonempty ∧
          (∀ n, (↑(E n) : Set X) ⊆ F) ∧
          (∀ n m, m < n → ∀ x ∈ E n, ∀ y ∈ E m, x ∉ N y) ∧
          ∀ x ∈ F, (∀ n y, y ∈ E n → x ∉ N y) →
            ∀ n y, y ∈ E n → y ∉ V x := by
  show_term bridge_discover
#print axioms residualBlocks
