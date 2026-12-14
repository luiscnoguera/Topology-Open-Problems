import Mathlib
open Set Filter Topology

-- A vanishing residual between moving rows preserves exact marked identities.
theorem relativeResidual {X : Type*} [MetricSpace X]
    (u v : ℕ → X) (e : ℕ → ℝ) (x y : X)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, dist (u n) (v n) ≤ e n) : x = y := by
  have hd : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (dist x y)) :=
    hu.dist hv
  have hle : dist x y ≤ 0 := le_of_tendsto_of_tendsto' hd he h
  exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

#print axioms relativeResidual

-- Scalar interval core of convex fibre interpolation.
theorem intervalInterpolation (a b x y t : ℝ)
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    a ≤ (1-t)*x+t*y ∧ (1-t)*x+t*y ≤ b := by
  have h0 : 0 ≤ 1-t := by linarith [ht.2]
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hx.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hy.1)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hx.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hy.2)]

#print axioms intervalInterpolation

theorem interpolationBoundary (x y t : ℝ) :
    (1-0)*x+0*y = x ∧ (1-1)*x+1*y = y ∧ (1-t)*x+t*x = x := by
  constructor
  · ring
  constructor <;> ring

#print axioms interpolationBoundary
