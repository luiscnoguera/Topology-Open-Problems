import Mathlib
open Set Topology

theorem laterCoordinateSeparates {A B C : Type*} (p : A → B) (r : B → C)
    {x y : A} (h : r (p x) ≠ r (p y)) : p x ≠ p y := by
  intro he
  exact h (congrArg r he)

theorem finiteStageBound {A B : Type*} [Fintype A] [Fintype B]
    (p : A → B) (hp : Function.Injective p) : Fintype.card A ≤ Fintype.card B :=
  Fintype.card_le_of_injective p hp

theorem recoverIntersection {A : Type*} {B : ℕ → Type*}
    (p : ∀ i, A → B i) (S T : Set A)
    (hS : ∀ x, x ∈ S ↔ ∀ i, p i x ∈ p i '' S)
    (hT : ∀ x, x ∈ T ↔ ∀ i, p i x ∈ p i '' T) :
    S ∩ T = {x | ∀ i, p i x ∈ (p i '' S) ∩ (p i '' T)} := by
  ext x
  constructor
  · intro h i
    exact ⟨(hS x).mp h.1 i, (hT x).mp h.2 i⟩
  · intro h
    exact ⟨(hS x).mpr (fun i => (h i).1), (hT x).mpr (fun i => (h i).2)⟩

#print axioms laterCoordinateSeparates
#print axioms finiteStageBound
#print axioms recoverIntersection
