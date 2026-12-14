import Mathlib
namespace CoordinateHeredity
open Set
def Large (Y : Set (Set ℕ)) (I : Set ℕ) : Prop :=
  ∀ a ∈ Y, (a ∩ I).Infinite
def Gamma (Y : Set (Set ℕ)) (I : Set ℕ) : Prop :=
  I.Infinite ∧ ∀ a ∈ Y, (I \ a).Finite
theorem no_large_split (Y : Set (Set ℕ))
    (h : ∀ I : Set ℕ, ∃ a ∈ Y, (a ∩ I).Finite ∨ (a ∩ Iᶜ).Finite) :
    ¬ ∃ I : Set ℕ, Large Y I ∧ Large Y Iᶜ := by
  rintro ⟨I,hI,hJ⟩
  obtain ⟨a,ha,he | he⟩ := h I
  · exact hI a ha he
  · exact hJ a ha he
theorem no_gamma (Y : Set (Set ℕ))
    (h : ∀ I : Set ℕ, I.Infinite → ∃ a ∈ Y, ¬ (I \ a).Finite) :
    ¬ ∃ I : Set ℕ, Gamma Y I := by
  rintro ⟨I,hI,hall⟩
  obtain ⟨a,ha,hn⟩ := h I hI
  exact hn (hall a ha)
theorem finite_intersection_of_subset (a I : Set ℕ) (h : a ⊆ Iᶜ) :
    (a ∩ I).Finite := by
  have he : a ∩ I = ∅ := by
    ext n
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    exact fun hn => h hn.1 hn.2
  rw [he]
  exact Set.finite_empty
theorem finite_trace {a I : Set ℕ} (h : a.Finite) (hs : I ⊆ a) : I.Finite :=
  Set.Finite.subset h hs
#print axioms finite_trace
#print axioms no_large_split
#print axioms no_gamma
#print axioms finite_intersection_of_subset
end CoordinateHeredity
