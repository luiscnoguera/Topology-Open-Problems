open Set Filter Topology
theorem arm {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] (s : Set X)
    (p : X) (h : p ∈ closure s) :
    ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 p) := by show_term bridge_discover
theorem separate {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (A B : Set X) (h : Disjoint (closure A) (closure B)) :
    ∃ f : C(X,ℝ), EqOn f 0 (closure A) ∧ EqOn f 1 (closure B) ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by show_term bridge_discover
