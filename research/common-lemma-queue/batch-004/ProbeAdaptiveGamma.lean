import Mathlib

open Set

def NCover (X : Type*) [TopologicalSpace X] (n : ℕ) (C : Set (Set X)) : Prop :=
  (∀ U ∈ C, IsOpen U ∧ U ≠ univ) ∧
  ∀ F : Finset X, F.card ≤ n → ∃ U ∈ C, (↑F : Set X) ⊆ U

def GammaSeq {X : Type*} (u : ℕ → Set X) : Prop :=
  ∀ x : X, ∃ N : ℕ, ∀ n ≥ N, x ∈ u n

theorem adaptiveGamma {X : Type*} [TopologicalSpace X] [T1Space X]
    (hselect : ∀ C : ℕ → Set (Set X),
      (∀ n, NCover X (n+1) (C n)) →
      ∃ u : ℕ → Set X, (∀ n, u n ∈ C n) ∧ GammaSeq u)
    (T : List (Set X) → Set (Set X))
    (hlegal : ∀ s, NCover X (s.length+1) (T s)) :
    ∃ u : ℕ → Set X,
      (∀ n, u n ∈ T (List.ofFn (fun i : Fin n => u i.val))) ∧ GammaSeq u := by
  show_term bridge_discover

#print axioms adaptiveGamma
