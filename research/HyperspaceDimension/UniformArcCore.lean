import Mathlib

namespace UniformArcRecovery

variable {X : Type*}

/-- Monotone heights of rooted meets yield the triangle inequality.
Only the two order inequalities for meet heights are required. -/
theorem meet_triangle (h : X → ℝ) (m : X → X → ℝ)
    (hle : ∀ x y, m x y ≤ h y)
    (hsymm : ∀ x y, m x y = m y x)
    (htripod : ∀ x y z, min (m x y) (m y z) ≤ m x z)
    (x y z : X) :
    h x + h z - 2 * m x z ≤
      (h x + h y - 2 * m x y) + (h y + h z - 2 * m y z) := by
  have ht := htripod x y z
  have hxy := hle x y
  have hyz : m y z ≤ h y := by
    rw [hsymm y z]
    exact hle z y
  rcases le_total (m x y) (m y z) with hc | hc
  · rw [min_eq_left hc] at ht
    linarith
  · rw [min_eq_right hc] at ht
    linarith

/-- If z lies between x and y and their meet-height identity holds,
then the recovered distances add exactly. -/
theorem meet_additive (hx hy hz a b c : ℝ)
    (h : a + b = hz + c) :
    hx + hy - 2*c = (hx + hz - 2*a) + (hz + hy - 2*b) := by
  linarith

/-- A finite sum of nonnegative weighted additive kernels remains additive. -/
theorem finite_weighted_additive {I : Type*} (s : Finset I)
    (w : I → ℝ) (p : I → X → X → ℝ) (x y z : X)
    (hp : ∀ i ∈ s, p i x y = p i x z + p i z y) :
    (∑ i ∈ s, w i * p i x y) =
      (∑ i ∈ s, w i * p i x z) + (∑ i ∈ s, w i * p i z y) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hp i hi, mul_add]

/-- A fixed separated coordinate in a finite sum gives a positive lower
bound independent of all other coordinates. -/
theorem weighted_separation {I : Type*} (s : Finset I)
    (w p : I → ℝ) (j : I) (hj : j ∈ s)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsep : 1 ≤ p j) :
    w j ≤ ∑ i ∈ s, w i * p i := by
  calc
    w j = w j * 1 := by ring
    _ ≤ w j * p j := mul_le_mul_of_nonneg_left hsep (hw j hj)
    _ ≤ ∑ i ∈ s, w i * p i :=
      Finset.single_le_sum (fun i hi => mul_nonneg (hw i hi) (hp i hi)) hj

#print axioms meet_triangle
#print axioms meet_additive
#print axioms finite_weighted_additive
#print axioms weighted_separation
end UniformArcRecovery
