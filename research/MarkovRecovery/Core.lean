import Mathlib
open Set
theorem finiteGridEquality {A : Type*} [DecidableEq A]
    (S T : Finset A) (h : S ⊆ T) (hc : S.card = T.card) : S = T :=
  Finset.eq_of_subset_of_card_le h (by omega)

theorem imageGridCard {A : Type*} [DecidableEq A]
    (f : A → A) (hf : Function.Injective f) (S T : Finset A)
    (h : S.image f ⊆ T) (hc : S.card = T.card) :
    S.image f = T := by
  apply Finset.eq_of_subset_of_card_le h
  rw [Finset.card_image_of_injective S hf, hc]

theorem markedGridTransport {A B : Type*} (f : A → B) (H C : Set A)
    (J : Set B) (hHC : H ⊆ C) (hH : f '' H = J)
    (hC : C ⊆ f ⁻¹' J) : f '' C = J := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hC hx
  · rw [← hH]
    exact Set.image_mono hHC

theorem labelUniqueness {A : Type*} (g h : A → A)
    (hne : ∀ x, g x ≠ h x) (x y : A)
    (a b : Bool)
    (ha : y = (if a then g x else h x))
    (hb : y = (if b then g x else h x)) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (hne x (hb.symm.trans ha))
  · exact False.elim (hne x (ha.symm.trans hb))
  · rfl

#print axioms finiteGridEquality
#print axioms imageGridCard
#print axioms markedGridTransport
#print axioms labelUniqueness
