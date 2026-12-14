import Mathlib
open Set Filter Topology

theorem relativeResidualBound {X : Type*} [MetricSpace X]
    (u v : ℕ → X) (e : ℕ → ℝ) (x y : X)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, dist (u n) (v n) ≤ e n) : dist x y ≤ 0 := by
  show_term bridge_discover

#print axioms relativeResidualBound
