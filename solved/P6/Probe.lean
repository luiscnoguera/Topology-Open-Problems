open Set Topology
theorem atBoundary {X : Type} [TopologicalSpace X] (f g : X → ℝ)
    (x : X) (hf : ContinuousAt f x) (h : g =ᶠ[𝓝 x] f) :
    ContinuousAt g x := by show_term bridge_discover
theorem insertMonotone {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (h : ∀ n, f n ≤ g n) : ∑' n, f n ≤ ∑' n, g n := by show_term bridge_discover
