import Mathlib
open Set Filter Topology
theorem compactConvergentSequence {X : Type*} [TopologicalSpace X]
    (u : ℕ → X) (x : X) (h : Tendsto u atTop (𝓝 x)) :
    IsCompact (insert x (range u)) := by
  show_term bridge_discover
#print axioms compactConvergentSequence

theorem finiteEventualIntersection {X : Type*} (F : Set (Set X)) (hF : F.Finite)
    (u : ℕ → X) (h : ∀ P ∈ F, ∀ᶠ i in atTop, u i ∈ P) :
    ∀ᶠ i in atTop, ∀ P ∈ F, u i ∈ P := by
  show_term bridge_discover
#print axioms finiteEventualIntersection
