import Mathlib
open Set
def cpClosed {X : Type*} [TopologicalSpace X] (C : Set (Set X)) : Prop :=
  ∀ S : Set (Set X), S ⊆ C → IsClosed (⋃₀ S)

theorem profileRecovery {X : Type*} [TopologicalSpace X] [T1Space X]
    [RegularSpace X] (G : ℕ → Set X → Set X)
    (hopen : ∀ n F, IsClosed F → IsOpen (G n F))
    (hstrat : ∀ F : Set X, IsClosed F →
      (F = (⋂ n, closure (G n F))) ∧ (F = (⋂ n, G n F)))
    (hmono : ∀ n (F H : Set X), IsClosed F → IsClosed H →
      F ⊆ H → G n F ⊆ G n H)
    (B : Set (Set X)) (hB : cpClosed B) :
    ∃ C : ℕ → Set (Set X), (∀ n, cpClosed (C n)) ∧
      ∀ A ∈ B, ∀ x ∈ interior A, ∃ (n : ℕ) (W : Set X),
        IsOpen W ∧ x ∈ W ∧ W ⊆ interior A ∧
        ∀ y ∈ W, ∀ z : X, (∀ D ∈ C n, y ∈ D ↔ z ∈ D) → z ∈ W := by
  show_term bridge_discover
#print axioms profileRecovery
