import Mathlib
open Set

def cpOpenBase {X : Type*} [TopologicalSpace X] (B : ℕ → Set (Set X)) : Prop :=
  (∀ n U, U ∈ B n → IsOpen U) ∧
  (∀ n (S : Set (Set X)), S ⊆ B n →
    closure (⋃₀ S) = ⋃₀ (closure '' S)) ∧
  ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ n V, V ∈ B n ∧ x ∈ V ∧ V ⊆ U

def cpClosedProfiles {X : Type*} [TopologicalSpace X] (C : Set (Set X)) : Prop :=
  ∀ S : Set (Set X), S ⊆ C → IsClosed (⋃₀ S)

theorem m1ProfileRecovery {X : Type*} [TopologicalSpace X] [T1Space X] [RegularSpace X]
    (hM1 : ∃ B : ℕ → Set (Set X), cpOpenBase B) :
    ∃ (B C : ℕ → Set (Set X)), cpOpenBase B ∧
      (∀ n, cpClosedProfiles (C n)) ∧
      ∀ k U, U ∈ B k → ∀ x ∈ U, ∃ (n : ℕ) (W : Set X),
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
        ∀ y ∈ W, ∀ z : X, (∀ D ∈ C n, y ∈ D ↔ z ∈ D) → z ∈ W := by
  show_term bridge_discover
#print axioms m1ProfileRecovery
