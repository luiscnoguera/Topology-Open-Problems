import Mathlib

namespace SquareAmplification

open Set

variable {X : Type*}

def insertFourth (a : X) (p : (X × X) × X) :
    (X × X) × (X × X) := (p.1, (p.2, a))

def dropFourth (p : (X × X) × (X × X)) : (X × X) × X :=
  (p.1, p.2.1)

theorem insert_injective (a : X) : Function.Injective (insertFourth a) := by
  intro u v h
  exact congrArg dropFourth h

theorem insert_continuous [TopologicalSpace X] (a : X) :
    Continuous (insertFourth a) := by
  unfold insertFourth
  fun_prop

theorem drop_continuous [TopologicalSpace X] :
    Continuous (dropFourth : (X × X) × (X × X) → (X × X) × X) := by
  unfold dropFourth
  fun_prop

theorem insert_image (a : X) (K : Set ((X × X) × X)) :
    insertFourth a '' K =
      (dropFourth ⁻¹' K) ∩ {p : (X × X) × (X × X) | p.2.2 = a} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, ha⟩
    refine ⟨dropFourth p, hp, ?_⟩
    rcases p with ⟨u, v, w⟩
    change w = a at ha
    subst w
    rfl

theorem insert_closed [TopologicalSpace X] [T1Space X]
    (a : X) (K : Set ((X × X) × X)) (hK : IsClosed K) :
    IsClosed (insertFourth a '' K) := by
  rw [insert_image]
  have h : Continuous (fun p : (X × X) × (X × X) => p.2.2) := by
    fun_prop
  exact (hK.preimage drop_continuous).inter
    (isClosed_singleton.preimage h)

/-- If a class admits X and excludes the fourth power, a square
counterexample occurs at one of two consecutive stages. -/
theorem two_square_obstruction {S : Type*} (square : S → S)
    (P : S → Prop) (x : S) (hx : P x)
    (hfour : ¬ P (square (square x))) :
    ∃ z, (z = x ∨ z = square x) ∧ P z ∧ ¬ P (square z) := by
  by_cases h : P (square x)
  · exact ⟨square x, Or.inr rfl, h, hfour⟩
  · exact ⟨x, Or.inl rfl, hx, h⟩

#print axioms insert_injective
#print axioms insert_continuous
#print axioms drop_continuous
#print axioms insert_image
#print axioms insert_closed
#print axioms two_square_obstruction

end SquareAmplification
