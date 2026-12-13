import Mathlib
namespace NullRepresentatives
noncomputable section
open Classical

theorem mutualTransport {X : Type*} [Preorder X] (r : X → X)
    (h1 : ∀ x, x ≤ r x) (h2 : ∀ x, r x ≤ x) (a b : X) :
    a ≤ b ↔ r a ≤ r b := by
  constructor
  · intro hab
    exact (h2 a).trans (hab.trans (h1 b))
  · intro hr
    exact (h1 a).trans (hr.trans (h2 b))

theorem faithfulRepresentation {P X : Type*} [PartialOrder P] [Preorder X]
    (f : P → X) (r : X → X)
    (hf : ∀ a b, a ≤ b ↔ f a ≤ f b)
    (h1 : ∀ x, x ≤ r x) (h2 : ∀ x, r x ≤ x) :
    Function.Injective (r ∘ f) ∧
      ∀ a b, a ≤ b ↔ r (f a) ≤ r (f b) := by
  have ht : ∀ a b, a ≤ b ↔ r (f a) ≤ r (f b) :=
    fun a b => (hf a b).trans (mutualTransport r h1 h2 (f a) (f b))
  refine ⟨?_,ht⟩
  intro a b hab
  change r (f a) = r (f b) at hab
  exact le_antisymm ((ht a b).mpr (le_of_eq hab)) ((ht b a).mpr (le_of_eq hab.symm))

theorem separatingCode {X I : Type*} (B : I → Set X)
    (hs : ∀ x y : X, x ≠ y → ∃ i, x ∈ B i ∧ y ∉ B i) :
    Function.Injective (fun x : X => fun i : I => if x ∈ B i then (1 : ℕ) else 0) := by
  classical
  intro x y h
  by_contra hne
  obtain ⟨i,hx,hy⟩ := hs x y hne
  have hi := congrFun h i
  simp [hx,hy] at hi

end
end NullRepresentatives
#print axioms NullRepresentatives.mutualTransport
#print axioms NullRepresentatives.faithfulRepresentation
#print axioms NullRepresentatives.separatingCode
