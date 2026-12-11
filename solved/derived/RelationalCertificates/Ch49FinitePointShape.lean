import Mathlib

namespace FinitePointShape
set_option autoImplicit false
set_option warningAsError true

/-- Strict common intercept feasibility for a finite residual set,
represented here by its attained extrema. -/
theorem intercept_iff (R : Set ℝ) (m M e : ℝ) (hm : m∈R) (hM : M∈R)
    (hb : ∀ x∈R, m≤x ∧ x≤M) :
    (∃ b, ∀ x∈R, |x-b|<e) ↔ M-m<2*e := by
  constructor
  · rintro ⟨b,h⟩
    have h1 := (abs_lt.mp (h m hm)).1
    have h2 := (abs_lt.mp (h M hM)).2
    linarith
  · intro h
    refine ⟨(m+M)/2,?_⟩
    intro x hx
    obtain ⟨h1,h2⟩ := hb x hx
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Exact three-point affine fit. The endpoint values are free,
and the middle value is fixed by barycentric interpolation. -/
theorem triple_fit_iff (x0 x1 x2 t e : ℝ) (ht : 0≤t) (ht' : t≤1) :
    (∃ l r, |x0-l|<e ∧ |x1-((1-t)*l+t*r)|<e ∧ |x2-r|<e) ↔
    |x1-((1-t)*x0+t*x2)|<2*e := by
  constructor
  · rintro ⟨l,r,h0,h1,h2⟩
    obtain ⟨h0l,h0u⟩ := abs_lt.mp h0
    obtain ⟨h1l,h1u⟩ := abs_lt.mp h1
    obtain ⟨h2l,h2u⟩ := abs_lt.mp h2
    have a := mul_le_mul_of_nonneg_left (le_of_lt h0l) (sub_nonneg.mpr ht')
    have b := mul_le_mul_of_nonneg_left (le_of_lt h0u) (sub_nonneg.mpr ht')
    have c := mul_le_mul_of_nonneg_left (le_of_lt h2l) ht
    have d := mul_le_mul_of_nonneg_left (le_of_lt h2u) ht
    exact abs_lt.mpr ⟨by nlinarith [b,d,h1l],by nlinarith [a,c,h1u]⟩
  · intro h
    let D := x1-((1-t)*x0+t*x2)
    have hD : -2*e<D ∧ D<2*e := abs_lt.mp h
    refine ⟨x0+D/2,x2+D/2,?_,?_,?_⟩
    · exact abs_lt.mpr ⟨by linarith [hD.1,hD.2],by linarith [hD.1,hD.2]⟩
    · have he : x1-((1-t)*(x0+D/2)+t*(x2+D/2))=D/2 := by
        dsimp [D]
        ring
      rw [he]
      exact abs_lt.mpr ⟨by linarith [hD.1,hD.2],by linarith [hD.1,hD.2]⟩
    · exact abs_lt.mpr ⟨by linarith [hD.1,hD.2],by linarith [hD.1,hD.2]⟩

theorem strict_example : ¬ |1-(1/2:ℝ)*3|<2*(1/4) := by norm_num

#print axioms intercept_iff
#print axioms triple_fit_iff
#print axioms strict_example
end FinitePointShape
