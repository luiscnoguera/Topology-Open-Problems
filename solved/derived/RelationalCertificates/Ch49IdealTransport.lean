import Mathlib

namespace IdealTransport
set_option autoImplicit false
set_option warningAsError true

def cusp (c b x y : ℝ) : ℝ := (y-b*x^2)^2-x^3*(c-x)

theorem cusp_c_identity (c b x y : ℝ) :
    -c*x^3+x*(-4*b*x*(y-b*x^2)-3*c*x^2+4*x^3)+2*y*(2*(y-b*x^2))
      =4*cusp c b x y := by
  unfold cusp
  ring

theorem cusp_b_identity (b x y : ℝ) :
    -2*x^2*(y-b*x^2)+x^2*(2*(y-b*x^2))=0 := by
  ring

theorem constant_zero_family (h s : ℝ) (hs : 0 ≤ s) :
    h^2*(h^2+s)=0 ↔ h=0 := by
  constructor
  · intro hz
    by_contra hn
    have hp : 0<h^2 := sq_pos_of_ne_zero hn
    exact (ne_of_gt (mul_pos hp (add_pos_of_pos_of_nonneg hp hs))) hz
  · rintro rfl
    simp

theorem positive_multiplier_zero (a f : ℝ) (ha : 0<a) :
    a*f=0 ↔ f=0 := by
  exact mul_eq_zero.trans (or_iff_right (ne_of_gt ha))

#print axioms cusp_c_identity
#print axioms cusp_b_identity
#print axioms constant_zero_family
#print axioms positive_multiplier_zero
end IdealTransport
