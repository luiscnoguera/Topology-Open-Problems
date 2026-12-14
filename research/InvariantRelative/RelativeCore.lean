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

-- Compact moving minima: a convergent competitor supplies the upper bound,
-- and the closed admissible graph supplies the lower bound at each limit.
theorem movingMinimum {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (f : Y → ℝ) (hf : Continuous f) (a z : ℕ → Y) (a0 : Y)
    (hz : Tendsto z atTop (𝓝 a0))
    (hcompare : ∀ n, f (a n) ≤ f (z n))
    (hlower : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ y,
      Tendsto (fun n => a (φ n)) atTop (𝓝 y) → f a0 ≤ f y) :
    Tendsto (fun n => f (a n)) atTop (𝓝 (f a0)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨y, _, ms, hms, hy⟩ := isCompact_univ.tendsto_subseq
    (fun n => mem_univ (a (ns n)))
  have hp : Tendsto (fun n => ns (ms n)) atTop atTop :=
    hns.comp hms.tendsto_atTop
  have hy' : Tendsto (fun n => a (ns (ms n))) atTop (𝓝 y) := hy
  have hfy : Tendsto (fun n => f (a (ns (ms n)))) atTop (𝓝 (f y)) :=
    (hf.tendsto y).comp hy'
  have hfz : Tendsto (fun n => f (z (ns (ms n)))) atTop (𝓝 (f a0)) :=
    (hf.tendsto a0).comp (hz.comp hp)
  have hle : f y ≤ f a0 :=
    le_of_tendsto_of_tendsto' hfy hfz (fun n => hcompare (ns (ms n)))
  have heq : f y = f a0 := le_antisymm hle (hlower _ hp y hy')
  exact ⟨ms, heq ▸ hfy⟩

#print axioms movingMinimum

-- The same stopping reparametrization is continuous in both applications.
theorem stopContinuous {M : Type*} [TopologicalSpace M]
    (G : M × ℝ → M) (c : M → ℝ) (hG : Continuous G) (hc : Continuous c) :
    Continuous (fun p : M × ℝ => G (p.1, p.2 * c p.1)) := by
  exact hG.comp (continuous_fst.prodMk (continuous_snd.mul (hc.comp continuous_fst)))

#print axioms stopContinuous

theorem stopBoundary {M : Type*} (G : M × ℝ → M) (c : M → ℝ) (A : Set M)
    (h0 : ∀ x, G (x,0) = x) (h1 : ∀ x, G (x,c x) ∈ A)
    (hz : ∀ x ∈ A, c x = 0) :
    (∀ x, G (x,0 * c x) = x) ∧ (∀ x, G (x,1 * c x) ∈ A) ∧
      (∀ x ∈ A, ∀ t : ℝ, G (x,t * c x) = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simpa using h0 x
  · intro x
    simpa using h1 x
  · intro x hx t
    simpa [hz x hx] using h0 x

#print axioms stopBoundary
