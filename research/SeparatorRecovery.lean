import Mathlib
open Set
namespace SeparatorRecovery
variable {X : Type*} [TopologicalSpace X]
def Partition (A C L R : Set X) : Prop :=
  IsClosed L ∧ IsClosed R ∧ L ∪ R = A ∧ L ∩ R = C
theorem glue_partition (A B C D L R M N : Set X)
    (h1 : Partition A C L R) (h2 : Partition B D M N)
    (hcross1 : L ∩ N ⊆ C ∪ D) (hcross2 : M ∩ R ⊆ C ∪ D) :
    Partition (A ∪ B) (C ∪ D) (L ∪ M) (R ∪ N) := by
  rcases h1 with ⟨hl,hr,ha,hc⟩
  rcases h2 with ⟨hm,hn,hb,hd⟩
  refine ⟨hl.union hm,hr.union hn,?_,?_⟩
  · rw [← ha,← hb]
    ext x
    simp only [mem_union]
    tauto
  · ext x
    rw [← hc,← hd] at hcross1 hcross2 ⊢
    constructor
    · rintro ⟨hx,hy⟩
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact Or.inl ⟨hx,hy⟩
      · exact hcross1 ⟨hx,hy⟩
      · exact hcross2 ⟨hx,hy⟩
      · exact Or.inr ⟨hx,hy⟩
    · rintro (hx|hx)
      · exact ⟨Or.inl hx.1,Or.inl hx.2⟩
      · exact ⟨Or.inr hx.1,Or.inr hx.2⟩
theorem partition_compatibility (A B C D L R M N : Set X)
    (h1 : Partition A C L R) (h2 : Partition B D M N) :
    Partition (A ∪ B) (C ∪ D) (L ∪ M) (R ∪ N) ↔
      L ∩ N ⊆ C ∪ D ∧ M ∩ R ⊆ C ∪ D := by
  constructor
  · intro h
    constructor
    · intro x hx
      rw [← h.2.2.2]
      exact ⟨Or.inl hx.1,Or.inr hx.2⟩
    · intro x hx
      rw [← h.2.2.2]
      exact ⟨Or.inr hx.1,Or.inl hx.2⟩
  · rintro ⟨h,h'⟩
    exact glue_partition A B C D L R M N h1 h2 h h'
theorem separator_open_sides (C L R : Set X) (h : Partition univ C L R) :
    IsOpen (Rᶜ) ∧ IsOpen (Lᶜ) ∧ Disjoint (Rᶜ) (Lᶜ) ∧ Rᶜ ∪ Lᶜ = Cᶜ := by
  rcases h with ⟨hl,hr,hu,hi⟩
  refine ⟨hr.isOpen_compl,hl.isOpen_compl,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    have ha : x ∈ L ∪ R := by rw [hu]; trivial
    exact ha.elim hy hx
  · rw [← hi,compl_inter,union_comm]
#print axioms partition_compatibility
#print axioms separator_open_sides
end SeparatorRecovery
