import Mathlib
open Set
def borelOmega {Y : Type*} [MeasurableSpace Y] (U : ℕ → Set Y) : Prop :=
  (∀ j, MeasurableSet (U j) ∧ U j ≠ univ) ∧
  ∀ F : Finset Y, ∃ j, (↑F : Set Y) ⊆ U j

def borelFinSelect (Y : Type*) [MeasurableSpace Y] : Prop :=
  ∀ U : ℕ → ℕ → Set Y, (∀ n, borelOmega (U n)) →
    ∃ H : ℕ → Finset ℕ, ∀ F : Finset Y, ∃ n j, j ∈ H n ∧ (↑F : Set Y) ⊆ U n j

theorem borelPairCapture (X : Set ℝ) [Infinite X]
    (hX : borelFinSelect X) (U : ℕ → ℕ → Set (X × X))
    (hU : ∀ n, borelOmega (U n)) :
    ∃ (V : ℕ → ℕ → Set X) (L : ℕ → ℕ → ℕ),
      (∀ n, borelOmega (V n)) ∧
      ∀ p : X × X, ∃ N : ℕ, ∀ n ≥ N, ∀ j,
        p.1 ∈ V n j → p.2 ∈ V n j → p ∈ U n (L n j) := by
  show_term bridge_discover
#print axioms borelPairCapture
