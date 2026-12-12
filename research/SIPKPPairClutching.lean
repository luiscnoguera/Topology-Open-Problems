import Mathlib

/-! The endpoint identities for parameterized pair maps on mapping tori.
The quotient construction, pair topology and radial extension are written
in the companion manuscript. -/

namespace SIPKPPairClutching

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The clutching condition is equivalent to equality of the relative
endpoint maps after normalizing by the initial marking. -/
theorem normalized_clutch (source : X ≃ₜ X) (target : Y ≃ₜ Y)
    (first last : X ≃ₜ Y) :
    (∀ x, target (last x) = first (source x)) ↔
    (∀ x, first.symm (last x) = first.symm (target.symm (first (source x)))) := by
  constructor
  · intro h x
    apply congrArg first.symm
    apply target.injective
    simpa only [Homeomorph.apply_symm_apply] using h x
  · intro h x
    have he := first.symm.injective (h x)
    simpa only [Homeomorph.apply_symm_apply] using congrArg target he

/-- A forward seam identity also identifies the seam for the inverse.
This is the gluing check needed to obtain a homeomorphism of pairs. -/
theorem inverse_clutch (source : X ≃ₜ X) (target : Y ≃ₜ Y)
    (first last : X ≃ₜ Y)
    (h : ∀ x, target (last x) = first (source x)) :
    ∀ y, source (last.symm y) = first.symm (target y) := by
  intro y
  have he := congrArg first.symm (h (last.symm y))
  simpa only [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply] using he.symm

/-- A continuously parameterized marking takes the designated pair to the
designated pair in both directions, so its complement is retained. -/
theorem complement_iff (mark : T → X ≃ₜ Y) (A : T → Set X) (B : T → Set Y)
    (pair : ∀ t, mark t '' A t = B t) (t : T) (x : X) :
    mark t x ∉ B t ↔ x ∉ A t := by
  rw [← pair t]
  constructor
  · intro h hx
    exact h ⟨x,hx,rfl⟩
  · rintro h ⟨y,hy,he⟩
    exact h ((mark t).injective he ▸ hy)

#print axioms normalized_clutch
#print axioms inverse_clutch
#print axioms complement_iff
end SIPKPPairClutching
