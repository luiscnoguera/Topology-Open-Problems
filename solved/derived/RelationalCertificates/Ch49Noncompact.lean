import Mathlib

namespace NoncompactTransport
set_option autoImplicit false
set_option warningAsError true

def escapeField (s x : ℝ) : ℝ := x*(s*x-1)

theorem zero_iff (s x : ℝ) :
    escapeField s x = 0 ↔ x=0 ∨ s*x=1 := by
  unfold escapeField
  rw [mul_eq_zero,sub_eq_zero]

theorem zero_gradient_margin (s x : ℝ) (h : escapeField s x=0) :
    |2*s*x-1|=1 := by
  rcases (zero_iff s x).mp h with hx | hx
  · rw [hx]
    norm_num
  · have h' : 2*s*x-1=1 := by linarith only [hx]
    rw [h']
    norm_num

theorem second_root (s : ℝ) (hs : 0<s) :
    escapeField s (1/s)=0 ∧ (1/s : ℝ)≠0 := by
  constructor
  · apply (zero_iff s (1/s)).mpr
    right
    field_simp [ne_of_gt hs]
  · exact div_ne_zero one_ne_zero (ne_of_gt hs)

theorem no_second_at_zero (x : ℝ) : escapeField 0 x=0 ↔ x=0 := by
  rw [zero_iff]
  simp

#print axioms zero_iff
#print axioms zero_gradient_margin
#print axioms second_root
#print axioms no_second_at_zero
end NoncompactTransport
