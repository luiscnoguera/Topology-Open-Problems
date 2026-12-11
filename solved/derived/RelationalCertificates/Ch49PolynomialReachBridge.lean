import Mathlib

namespace PolynomialReachBridge
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

/-- The equidistance identity used for two nearest points. -/
theorem equal_distance {I : Type} [Fintype I] (x p q : I → ℝ)
    (he : (∑ i, (x i-p i)^2) = ∑ i, (x i-q i)^2) :
    2*(∑ i, (x i-p i)*(q i-p i)) = ∑ i, (q i-p i)^2 := by
  have hid : (∑ i, (x i-q i)^2) =
      (∑ i, (x i-p i)^2) - 2*(∑ i, (x i-p i)*(q i-p i)) +
      ∑ i, (q i-p i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

/-- Quantitative chord margin excludes distinct nearest points below mu/M.
The analytic Taylor and normal-space premises are supplied in the written theorem. -/
theorem chord_radius (r mu M d inner : ℝ) (hM : 0 < M) (hd : 0 < d)
    (he : 2*inner=d) (hc : 2*mu*inner ≤ r*M*d) :
    mu/M ≤ r := by
  have h : mu*d ≤ (r*M)*d := by
    calc
      mu*d = 2*mu*inner := by rw [← he]; ring
      _ ≤ r*M*d := hc
  exact (div_le_iff₀ hM).mpr ((mul_le_mul_right hd).mp h)

/-- Scalar instance of the KKT Schur-complement margin. -/
theorem schur_scalar (a b mu : ℝ) (hb : 0<b) (hb' : b≤5/4)
    (ha : mu^2≤a^2) :
    (4/5)*mu^2≤a^2/b := by
  apply (le_div_iff₀ hb).mpr
  calc
    (4/5)*mu^2*b ≤ (4/5)*mu^2*(5/4) :=
      mul_le_mul_of_nonneg_left hb' (mul_nonneg (by norm_num) (sq_nonneg mu))
    _ = mu^2 := by ring
    _ ≤ a^2 := ha

/-- Absolute coefficients of a convolution are bounded by convolution
of nonnegative scalar majorants. -/
theorem convolution_bound {I : Type} [Fintype I] (a b A B : I → ℝ)
    (ha : ∀ i, |a i|≤A i) (hb : ∀ i, |b i|≤B i) :
    |∑ i, a i*b i|≤∑ i, A i*B i := by
  have h (i : I) : |a i*b i|≤A i*B i := by
    rw [abs_mul]
    exact mul_le_mul (ha i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  apply abs_le.mpr
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => (abs_le.mp (h i)).1
  · exact Finset.sum_le_sum fun i _ => (abs_le.mp (h i)).2

theorem sphere_margin (R : ℝ) : (2*R)/2=R := by ring

#print axioms equal_distance
#print axioms chord_radius
#print axioms schur_scalar
#print axioms convolution_bound
#print axioms sphere_margin
end PolynomialReachBridge
