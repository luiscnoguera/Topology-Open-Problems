import Mathlib

namespace FactorCapture

def lower (m : Fin 3) (i : Fin 2) : Bool :=
  (m == 0) || ((m == 1) && (i == 0)) || ((m == 2) && (i == 1))

def upper (m : Fin 3) (j : Fin 2) : Bool :=
  ((m == 0) && (j == 0)) || (m == 1) || ((m == 2) && (j == 1))

theorem chain_lift : ∀ i j : Fin 2, ∃ m : Fin 3,
    lower m i = true ∧ upper m j = true := by decide

theorem lower_pair_cover : ∀ m n : Fin 3, m ≠ n →
    ∀ i : Fin 2, lower m i = true ∨ lower n i = true := by decide

theorem upper_pair_cover : ∀ m n : Fin 3, m ≠ n →
    ∀ j : Fin 2, upper m j = true ∨ upper n j = true := by decide

theorem lower_rows_distinct : ∀ m n : Fin 3, m ≠ n →
    ∃ i : Fin 2, lower m i ≠ lower n i := by decide

theorem upper_rows_distinct : ∀ m n : Fin 3, m ≠ n →
    ∃ j : Fin 2, upper m j ≠ upper n j := by decide

theorem no_global_middle : ∀ m : Fin 3,
    ¬ ((∀ i : Fin 2, lower m i = true) ∧
      (∀ j : Fin 2, upper m j = true)) := by decide

/-- The open-map lifting constraint rules out every noninjective grouping. -/
theorem open_grouping_injective {Z : Type*} (q : Fin 3 → Z)
    (h : ∀ m n, q m = q n → ∀ j, upper n j = true → upper m j = true) :
    Function.Injective q := by
  intro m n he
  by_contra hn
  obtain ⟨j, hj⟩ := upper_rows_distinct m n hn
  cases hm : upper m j <;> cases hk : upper n j
  · exact hj (hm.trans hk.symm)
  · have ht := h m n he j hk
    simp [hm] at ht
  · have ht := h n m he.symm j hm
    simp [hk] at ht
  · exact hj (hm.trans hk.symm)

/-- The closed-map lifting constraint rules out every noninjective grouping. -/
theorem closed_grouping_injective {Z : Type*} (q : Fin 3 → Z)
    (h : ∀ m n, q m = q n → ∀ i, lower n i = true → lower m i = true) :
    Function.Injective q := by
  intro m n he
  by_contra hn
  obtain ⟨i, hi⟩ := lower_rows_distinct m n hn
  cases hm : lower m i <;> cases hk : lower n i
  · exact hi (hm.trans hk.symm)
  · have ht := h m n he i hk
    simp [hm] at ht
  · have ht := h n m he.symm i hm
    simp [hk] at ht
  · exact hi (hm.trans hk.symm)

/-- A section would choose one representative retaining the union of both
incidence rows of its entire block. No such choice exists for a merged block. -/
theorem section_grouping_injective {Z : Type*} (q : Fin 3 → Z)
    (h : ∀ m, ∃ r, q r = q m ∧ ∀ n, q n = q m →
      (∀ i, lower n i = true → lower r i = true) ∧
      (∀ j, upper n j = true → upper r j = true)) :
    Function.Injective q := by
  intro m n he
  by_contra hn
  obtain ⟨r, _, hr⟩ := h m
  have hm := hr m rfl
  have hk := hr n he.symm
  apply no_global_middle r
  constructor
  · intro i
    rcases lower_pair_cover m n hn i with hi | hi
    · exact hm.1 i hi
    · exact hk.1 i hi
  · intro j
    rcases upper_pair_cover m n hn j with hj | hj
    · exact hm.2 j hj
    · exact hk.2 j hj

#print axioms chain_lift
#print axioms lower_pair_cover
#print axioms upper_pair_cover
#print axioms open_grouping_injective
#print axioms closed_grouping_injective
#print axioms section_grouping_injective

end FactorCapture
