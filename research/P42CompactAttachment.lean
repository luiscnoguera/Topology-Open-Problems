import Mathlib

namespace P42CompactAttachment

open Set
universe u v
variable {X : Type u} [TopologicalSpace X] [NormalSpace X]
variable {ι : Type v} [Finite ι]

/-- All finite empty-intersection patterns survive a simultaneous open swelling. -/
theorem finite_nerve_swelling (F : ι → Set X) (hF : ∀ i, IsClosed (F i)) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i)) ∧ (∀ i, F i ⊆ O i) ∧
      ∀ J : Finset ι, (⋂ i ∈ J, O i).Nonempty → (⋂ i ∈ J, F i).Nonempty := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let Bad := {J : Finset ι // ¬ (⋂ i ∈ J, F i).Nonempty}
  have hup (J : Bad) : ∃ N : ι → Set X,
      (∀ i, IsOpen (N i)) ∧ (∀ i, F i ⊆ N i) ∧ ¬ (⋂ i ∈ J.val, N i).Nonempty := by
    let U (i : J.val) := (F i.val)ᶜ
    have hcov : ⋃ i, U i = univ := by
      apply eq_univ_of_forall
      intro x
      by_contra hx
      apply J.property
      refine ⟨x,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
      by_contra h
      exact hx (mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩)
    obtain ⟨D,hD,hDc,hDU⟩ := exists_iUnion_eq_closed_subset
      (u := U) (fun i => (hF i.val).isOpen_compl)
      (fun _ => Set.toFinite _) hcov
    let N (i : ι) := if hi : i ∈ J.val then (D ⟨i,hi⟩)ᶜ else univ
    refine ⟨N,?_,?_,?_⟩
    · intro i
      by_cases hi : i ∈ J.val
      · simpa [N,hi] using (hDc ⟨i,hi⟩).isOpen_compl
      · simp [N,hi]
    · intro i
      by_cases hi : i ∈ J.val
      · rw [show N i = (D ⟨i,hi⟩)ᶜ from dif_pos hi]
        exact fun x hx hd => (hDU ⟨i,hi⟩ hd) hx
      · simp [N,hi]
    · rintro ⟨x,hx⟩
      have hxD : x ∈ ⋃ i, D i := by rw [hD]; trivial
      obtain ⟨i,hDi⟩ := mem_iUnion.mp hxD
      have hxN := mem_iInter.mp (mem_iInter.mp hx i.val) i.property
      exact (show x ∉ D i by simpa [N,i.property] using hxN) hDi
  choose N hNo hsub hneg using hup
  let O (i : ι) := ⋂ J : Bad, N J i
  haveI : Finite Bad := inferInstanceAs (Finite {J : Finset ι // ¬ (⋂ i ∈ J, F i).Nonempty})
  refine ⟨O,fun i => isOpen_iInter_of_finite fun J => hNo J i,?_,?_⟩
  · intro i x hx
    exact mem_iInter.mpr fun J => hsub J i hx
  · intro J h
    by_cases hJ : (⋂ i ∈ J, F i).Nonempty
    · exact hJ
    · exfalso
      obtain ⟨x,hx⟩ := h
      exact hneg ⟨J,hJ⟩ ⟨x,mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
        mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx i) hi) ⟨J,hJ⟩⟩

#print axioms finite_nerve_swelling
end P42CompactAttachment
