import Mathlib

namespace InformationLogic

variable {X O T : Type*}

def Accepts (C : Set X) (R : O → X → Prop) (v : O) : Prop :=
  ∀ x ∈ C, R v x

theorem refinement {C D : Set X} {R : O → X → Prop} {v : O}
    (h : D ⊆ C) (hv : Accepts C R v) : Accepts D R v := by
  intro x hx
  exact hv x (h hx)

theorem property_refinement {C D : Set X} {I : X → T} {t : T}
    (h : D ⊆ C) (hI : ∀ x ∈ C, I x = t) :
    ∀ x ∈ D, I x = t := by
  intro x hx
  exact hI x (h hx)

theorem incompatible_pair {C : Set X} {R : O → X → Prop} {x y : X}
    (hx : x ∈ C) (hy : y ∈ C)
    (h : ∀ v, ¬ (R v x ∧ R v y)) :
    ¬ ∃ v, Accepts C R v := by
  rintro ⟨v, hv⟩
  exact h v ⟨hv x hx, hv y hy⟩

theorem ratio_obstruction (e r : ℝ) (he : 0 < e) (he' : e < 1 / 10)
    (h₁ : r * (1 - 2 * e) ≤ 1 + 2 * e)
    (h₂ : 2 - 2 * e ≤ r * (1 + 2 * e)) : False := by
  have hp : 0 ≤ 1 - 2 * e := by linarith
  have hq : 0 ≤ 1 + 2 * e := by linarith
  have ha := mul_le_mul_of_nonneg_right h₁ hq
  have hb := mul_le_mul_of_nonneg_right h₂ hp
  nlinarith [ha, hb]

#print axioms refinement
#print axioms property_refinement
#print axioms incompatible_pair
#print axioms ratio_obstruction

end InformationLogic
