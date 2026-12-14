import Mathlib

namespace DualTests

variable {E I : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear functional bounded on one finite-observation neighborhood
vanishes on its invisible directions. -/
theorem vanishes_invisible (e : E →ₗ[ℝ] (I → ℝ)) (L : E →ₗ[ℝ] ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ x, (∀ i, |e x i| < δ) → |L x| ≤ 1)
    (x : E) (hx : e x = 0) : L x = 0 := by
  by_contra hn
  let c : ℝ := 2 / L x
  have he : e (c • x) = 0 := by rw [map_smul, hx, smul_zero]
  have hb := h (c • x) (fun i => by rw [he]; simpa using hδ)
  have hL : L (c • x) = 2 := by
    rw [map_smul, smul_eq_mul]
    dsimp [c]
    field_simp
  rw [hL] at hb
  norm_num at hb

/-- Equal finite observations imply equal functional values. -/
theorem fibre_recovery (e : E →ₗ[ℝ] (I → ℝ)) (L : E →ₗ[ℝ] ℝ)
    (h : ∀ x, e x = 0 → L x = 0)
    (x y : E) (he : e x = e y) : L x = L y := by
  have hz : e (x-y) = 0 := by rw [map_sub, he, sub_self]
  have hl := h (x-y) hz
  rwa [map_sub, sub_eq_zero] at hl

/-- The finite interpolation map recovers the functional on every vector. -/
theorem reconstruction [Fintype I] [DecidableEq I]
    (e : E →ₗ[ℝ] (I → ℝ)) (L : E →ₗ[ℝ] ℝ)
    (h : ∀ x, e x = 0 → L x = 0)
    (v : I → E) (hv : ∀ i j, e (v i) j = if i = j then 1 else 0)
    (x : E) : L x = ∑ i, e x i * L (v i) := by
  classical
  let y : E := ∑ i, e x i • v i
  have he : e y = e x := by
    ext j
    simp [y, map_sum, map_smul, Finset.sum_apply, hv, smul_eq_mul]
  calc
    L x = L y := fibre_recovery e L h x y he.symm
    _ = _ := by simp [y, map_sum, map_smul, smul_eq_mul]

end DualTests
#print axioms DualTests.vanishes_invisible
#print axioms DualTests.fibre_recovery
#print axioms DualTests.reconstruction
