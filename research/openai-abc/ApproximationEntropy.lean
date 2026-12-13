import Mathlib

namespace OpenAIABCAppendix

/-- The optimization after the penultimate display in Lemma 5.1.
The hypothesis is the scalar inequality already obtained from (5.2). -/
theorem entropy_bound_from_exponential {delta w u : ℝ} (hw : 0 < w)
    (hu : 0 < u) (hu1 : u < 1)
    (h : ∀ z > 0, Real.exp (-delta / w) ≥ Real.exp (-u * z) - Real.exp (-z)) :
    delta ≤ w * ((-u * Real.log u - (1-u) * Real.log (1-u)) / (1-u)) := by
  have hd : 0 < 1 - u := by linarith
  let z := -Real.log u / (1-u)
  have hz : 0 < z := div_pos (neg_pos.mpr (Real.log_neg hu hu1)) hd
  have hz_eq : z * (1-u) = -Real.log u := (div_mul_cancel₀ _ hd.ne')
  have hsplit : -z = Real.log u + (-u * z) := by nlinarith [hz_eq]
  have hsmall : Real.exp (-z) = u * Real.exp (-u * z) := by
    rw [hsplit, Real.exp_add, Real.exp_log hu]
  have hprod : (1-u) * Real.exp (-u * z) ≤ Real.exp (-delta / w) := by
    have hh := h z hz
    rw [hsmall] at hh
    linarith
  have hlog := Real.log_le_log (mul_pos hd (Real.exp_pos _)) hprod
  rw [Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  have hh : delta / w ≤ u * z - Real.log (1-u) := by
    rw [neg_div] at hlog
    linarith
  have heq : u * z - Real.log (1-u) =
      (-u * Real.log u - (1-u) * Real.log (1-u)) / (1-u) := by
    dsimp [z]
    field_simp [hd.ne']
  rw [heq] at hh
  simpa [mul_comm] using (div_le_iff₀ hw).mp hh

/-- Exponentiating the rescaled logarithmic inequality in the proof of Lemma 5.1. -/
theorem exponential_from_local_log {delta w u z : ℝ}
    (h : 0 ≤ Real.log (Real.exp (-delta / w) + Real.exp (-z)) + u * z) :
    Real.exp (-delta / w) ≥ Real.exp (-u * z) - Real.exp (-z) := by
  have hlog : -u * z ≤ Real.log (Real.exp (-delta / w) + Real.exp (-z)) := by
    linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity)] at he
  linarith

/-- If u is zero, the same exponential hypothesis forces delta ≤ 0. -/
theorem zero_weight_limit {delta w : ℝ} (hw : 0 < w)
    (h : ∀ z > 0, Real.exp (-delta / w) ≥ 1 - Real.exp (-z)) :
    delta ≤ 0 := by
  by_contra! hd
  let a := Real.exp (-delta / w)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by
    change Real.exp (-delta / w) < 1
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (by linarith) hw)
  let q := (1 - a) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hz : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hb := h (-Real.log q) hz
  rw [neg_neg, Real.exp_log hq0] at hb
  change 1 - q ≤ a at hb
  dsimp [q] at hb
  linarith

/-- The zero-helper case corresponds to setting exp(-delta/w)=0. -/
theorem zero_helper_incompatible {u : ℝ} (hu : u < 1) :
    ¬ (∀ z > (0 : ℝ), Real.exp (-u * z) - Real.exp (-z) ≤ 0) := by
  intro h
  have hh := h 1 (by norm_num)
  have he : Real.exp (-u * 1) ≤ Real.exp (-(1 : ℝ)) := by linarith
  have hU := Real.exp_le_exp.mp he
  linarith

/-- Entropy simplification used in §5.2 after the local approximation bound. -/
theorem binary_entropy_upper {u : ℝ} (hu : u < 1) :
    -u * Real.log u - (1-u) * Real.log (1-u) ≤ u * (1 - Real.log u) := by
  have hd : 0 < 1-u := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hd
  have hm := mul_le_mul_of_nonneg_left hl hd.le
  have hi : (1-u) * (1-u)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
  rw [mul_sub, mul_one, hi] at hm
  linarith

#print axioms binary_entropy_upper
#print axioms zero_helper_incompatible
#print axioms entropy_bound_from_exponential
#print axioms exponential_from_local_log
#print axioms zero_weight_limit

end OpenAIABCAppendix
