import Mathlib

namespace BinarySeparatorRecovery
open Set
variable {X I : Type*}

noncomputable def recover (O : I → Set X) (G H : Set X) (i0 i : I) : Set X := by
  classical
  exact (G ∩ O i) ∪ (if i = i0 then H else ∅)

theorem recover_open [TopologicalSpace X] (O : I → Set X) (G H : Set X) (i0 : I)
    (hO : ∀ i, IsOpen (O i)) (hG : IsOpen G) (hH : IsOpen H) :
    ∀ i, IsOpen (recover O G H i0 i) := by
  classical
  intro i
  by_cases hi : i = i0
  · simpa [recover, hi] using (hG.inter (hO i)).union hH
  · simpa [recover, hi] using hG.inter (hO i)

theorem recover_contains (F O : I → Set X) (G H : Set X) (i0 : I)
    (hF : ∀ i, F i ⊆ O i) (hG : ∀ i, F i ⊆ G) :
    ∀ i, F i ⊆ recover O G H i0 i := by
  classical
  intro i x hx
  exact Or.inl ⟨hG i hx, hF i hx⟩

theorem recover_disjoint (O : I → Set X) (G H : Set X) (i0 : I)
    (hO : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hGH : Disjoint G H) :
    ∀ i j, i ≠ j → Disjoint (recover O G H i0 i) (recover O G H i0 j) := by
  classical
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases hxi with hi | hi
  · rcases hxj with hj | hj
    · exact (Set.disjoint_left.mp (hO i j hij)) hi.2 hj.2
    · by_cases hj0 : j = i0
      · exact (Set.disjoint_left.mp hGH) hi.1 (by simpa [hj0] using hj)
      · simpa [hj0] using hj
  · by_cases hi0 : i = i0
    · have hh : x ∈ H := by simpa [hi0] using hi
      rcases hxj with hj | hj
      · exact (Set.disjoint_left.mp hGH) hj.1 hh
      · have hj0 : j ≠ i0 := by intro h; exact hij (hi0.trans h.symm)
        simpa [hj0] using hj
    · simpa [hi0] using hi

theorem recover_union (O : I → Set X) (G H : Set X) (i0 : I)
    (hG : G ⊆ ⋃ i, O i) :
    (⋃ i, recover O G H i0 i) = G ∪ H := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases hi with hg | hh
    · exact Or.inl hg.1
    · by_cases he : i = i0
      · exact Or.inr (by simpa [he] using hh)
      · simpa [he] using hh
  · rintro (hg | hh)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hG hg)
      exact mem_iUnion.mpr ⟨i, Or.inl ⟨hg, hi⟩⟩
    · exact mem_iUnion.mpr ⟨i0, Or.inr (by simpa using hh)⟩

/-- Delete all closure collisions while retaining the original subspace. -/
def collisionHull (_A : Set X) (C : ℕ → ℕ → Set X) : Set X :=
  {x | ∀ n i j : ℕ, i ≠ j → ¬ (x ∈ C n i ∧ x ∈ C n j)}

theorem hull_contains (A : Set X) (C : ℕ → ℕ → Set X)
    (h : ∀ n i j, i ≠ j → Disjoint (C n i ∩ A) (C n j ∩ A)) :
    A ⊆ collisionHull A C := by
  intro x hx n i j hij hxC
  exact Set.disjoint_left.mp (h n i j hij) ⟨hxC.1,hx⟩ ⟨hxC.2,hx⟩

theorem hull_disjoint (A : Set X) (C : ℕ → ℕ → Set X)
    (n i j : ℕ) (hij : i ≠ j) :
    Disjoint (C n i ∩ collisionHull A C) (C n j ∩ collisionHull A C) := by
  rw [Set.disjoint_left]
  intro x hi hj
  exact hi.2 n i j hij ⟨hi.1,hj.1⟩

/-- Two distinct omitted levels cannot both omit the same point. -/
theorem two_levels_cover (f : X → ℝ) (a b : ℝ) (hab : a < b) :
    ({x | f x < a} ∪ {x | a < f x}) ∪
    ({x | f x < b} ∪ {x | b < f x}) = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  by_cases h : f x < a
  · exact Or.inl (Or.inl h)
  · by_cases h' : a < f x
    · exact Or.inl (Or.inr h')
    · exact Or.inr (Or.inl (by linarith))

#print axioms recover_open
#print axioms recover_contains
#print axioms recover_disjoint
#print axioms recover_union
#print axioms hull_contains
#print axioms hull_disjoint
#print axioms two_levels_cover

end BinarySeparatorRecovery
