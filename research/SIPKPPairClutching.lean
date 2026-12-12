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

/-- The quotient by the seam identifications of a cut cylinder. -/
inductive Seam {A I : Type*} (h : A ≃ A) (start stop : I) :
    I × A → I × A → Prop
  | glue (x : A) : Seam h start stop (stop,x) (start,h x)

/-- Compatible markings induce inverse maps on the actual seam quotients.
Topology on these quotients is handled by the written descent argument. -/
def seamQuotientEquiv {A B I : Type*} (start stop : I) (source : A ≃ A) (target : B ≃ B)
    (mark : I → A ≃ B) (h : ∀ x, target (mark stop x) = mark start (source x)) :
    Quot (Seam source start stop) ≃ Quot (Seam target start stop) where
  toFun := Quot.lift (fun p => Quot.mk (Seam target start stop) (p.1,mark p.1 p.2)) (by
    intro x y he
    cases he with
    | glue x =>
      apply Quot.sound
      change Seam target start stop (stop,mark stop x) (start,mark start (source x))
      rw [← h x]
      exact Seam.glue _)
  invFun := Quot.lift (fun p => Quot.mk (Seam source start stop) (p.1,(mark p.1).symm p.2)) (by
    intro x y he
    cases he with
    | glue y =>
      apply Quot.sound
      change Seam source start stop (stop,(mark stop).symm y)
        (start,(mark start).symm (target y))
      have hh := congrArg (mark start).symm (h ((mark stop).symm y))
      simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hh
      rw [hh]
      exact Seam.glue _)
  left_inv := by
    intro z
    induction z using Quot.inductionOn with
    | _ p =>
      change Quot.mk _ (p.1,(mark p.1).symm (mark p.1 p.2)) = Quot.mk _ p
      rw [Equiv.symm_apply_apply]
  right_inv := by
    intro z
    induction z using Quot.inductionOn with
    | _ p =>
      change Quot.mk _ (p.1,mark p.1 ((mark p.1).symm p.2)) = Quot.mk _ p
      rw [Equiv.apply_symm_apply]

#print axioms seamQuotientEquiv
#print axioms normalized_clutch
#print axioms inverse_clutch
#print axioms complement_iff
end SIPKPPairClutching
