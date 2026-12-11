import Mathlib

namespace ShapeCurvatureObstruction
set_option autoImplicit false
set_option warningAsError true

theorem scale_lower (c d D w e : ℝ) (hD : 0<D) (hc : 0<c)
    (hd : d≤D) (h : w-2*e≤c*d) : (w-2*e)/D≤c :=
  (div_le_iff₀ hD).mpr (h.trans (mul_le_mul_of_nonneg_left hd hc.le))

theorem reference_curvature_bound (e c k : ℝ) (he : e≤1/40) (hk : 0≤k)
    (h : |k-c|≤20*e*(k+1)) : k≤2*c+1 := by
  have h0 : k-c≤20*e*(k+1) := (abs_le.mp h).2
  have h1 : 20*e*(k+1)≤(1/2)*(k+1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

theorem common_center (k b c0 c1 r0 r1 : ℝ)
    (h0 : |k-c0|≤r0) (h1 : |k-c1*b|≤r1) :
    |c1*b-c0|≤r0+r1 := by
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  exact abs_le.mpr ⟨by linarith [h0'.1,h1'.2],by linarith [h0'.2,h1'.1]⟩

theorem oscillation (a b center E : ℝ)
    (ha : |a-center|≤E) (hb : |b-center|≤E) : |a-b|≤2*E := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith [ha'.1,hb'.2],by linarith [ha'.2,hb'.1]⟩

theorem example_threshold :
    (160:ℝ)*4*(6+3*4)*(1/1000000)<1/8 := by norm_num

#print axioms scale_lower
#print axioms reference_curvature_bound
#print axioms common_center
#print axioms oscillation
#print axioms example_threshold
end ShapeCurvatureObstruction
