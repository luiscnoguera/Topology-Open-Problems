import Mathlib
open Set
open scoped BigOperators

def qPartition {X I : Type*} [TopologicalSpace X] (w : I → X → ℝ) : Prop :=
  (∀ i, Continuous (w i)) ∧ (∀ i x, 0 ≤ w i x) ∧
  LocallyFinite (fun i => {x | 0 < w i x}) ∧ (∀ x, ∑' i, w i x = 1)

-- P^gamma normal-cover refinement input restricted to I, and the full countable
-- locally finite partition extension input. No closedness assumption on A.
theorem supportExpansion {X I : Type*} [TopologicalSpace X] [T1Space X]
    (hreg : ∀ (F : Set X), IsClosed F → ∀ x : X, x ∉ F →
      ∃ g : X → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
        g x = 0 ∧ ∀ y ∈ F, g y = 1)
    (A : Set X)
    (hC : ∀ g : A → ℝ, Continuous g → ∃ G : X → ℝ, Continuous G ∧ ∀ a : A, G a.val = g a)
    (hP : ∀ (U : I → Set A) (w : I → A → ℝ),
      (∀ i, IsOpen (U i)) → qPartition w →
      (∀ i, {a | 0 < w i a} ⊆ U i) →
      ∃ v : I → X → ℝ, qPartition v ∧ ∀ i (a : A), 0 < v i a.val → a ∈ U i)
    (hcount : ∀ w : ℕ → A → ℝ, qPartition w →
      ∃ v : ℕ → X → ℝ, qPartition v ∧ ∀ i (a : A), v i a.val = w i a)
    (phi : I → A → ℝ) (hphi : qPartition phi) :
    ∃ u : I → X → ℝ,
      (∀ i, Continuous (u i)) ∧ (∀ i x, 0 ≤ u i x ∧ u i x ≤ 1) ∧
      LocallyFinite (fun i => {x | 0 < u i x}) ∧
      (∀ i (a : A), a ∈ closure {b : A | 0 < phi i b} → 0 < u i a.val) := by
  show_term bridge_discover
#print axioms supportExpansion
