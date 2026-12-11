import Mathlib

namespace CuspContact
set_option autoImplicit false
set_option warningAsError true

/-- No fixed positive comparison constants can bound a cubic
branch gap by a quintic branch gap near the cusp. -/
theorem cubic_quintic_obstruction (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ¬ (∀ t : ℝ, 0<t → t<1 → a*t^3≤b*t^5) := by
  intro h
  let t := min (1/2 : ℝ) (a/(2*b))
  have ht : 0<t := lt_min (by norm_num) (div_pos ha (by positivity))
  have ht' : t<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : t≤a/(2*b) := min_le_right _ _
  have hbt : b*t≤a/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*b)).mp hsmall
    nlinarith
  have hcancel : a≤b*t^2 := by
    apply (mul_le_mul_right (pow_pos ht 3)).mp
    calc
      a*t^3≤b*t^5 := h t ht ht'
      _ = (b*t^2)*t^3 := by ring
  have hsq : t^2≤t := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht'.le)]
  have hh := mul_le_mul_of_nonneg_left hsq hb.le
  linarith

theorem cusp_square (s r : ℝ) : (s^3*r)^2=(s^2)^3*r^2 := by ring

#print axioms cubic_quintic_obstruction
#print axioms cusp_square
end CuspContact
