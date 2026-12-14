import Mathlib
open Set Filter Topology

theorem twoCutCollapse {X : Type*} [MetricSpace X] (A : X → X → Set X)
    (small : ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : X, dist x y < δ → ∀ a ∈ A x y, ∀ b ∈ A x y, dist a b < e)
    (u v : ℕ → X) (p a b : X) (hab : a ≠ b)
    (hu : Tendsto u atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 p))
    (hm : ∀ᶠ n in atTop, a ∈ A (u n) (v n) ∧ b ∈ A (u n) (v n)) : False := by
  obtain ⟨δ, hd, hs⟩ := small (dist a b) (dist_pos.mpr hab)
  have hu' : ∀ᶠ n in atTop, dist (u n) p < δ / 2 :=
    (Metric.tendsto_nhds.mp hu) _ (by linarith)
  have hv' : ∀ᶠ n in atTop, dist (v n) p < δ / 2 :=
    (Metric.tendsto_nhds.mp hv) _ (by linarith)
  have hbad : ∀ᶠ _n in (atTop : Filter ℕ), False := by
    filter_upwards [hu', hv', hm] with n h1 h2 h3
    have htri := dist_triangle (u n) p (v n)
    rw [dist_comm p (v n)] at htri
    have hxy : dist (u n) (v n) < δ := by linarith
    exact (lt_irrefl (dist a b)) (hs _ _ hxy _ h3.1 _ h3.2)
  obtain ⟨_, h⟩ := hbad.exists
  exact h

theorem markedSeparation {X : Type*} [MetricSpace X] (u v p : X) (δ : ℝ)
    (hu : dist u p < δ / 2) (hv : dist v p < δ / 2) :
    dist u v < δ := by
  have h := dist_triangle u p v
  rw [dist_comm p v] at h
  linarith

#print axioms twoCutCollapse
#print axioms markedSeparation
