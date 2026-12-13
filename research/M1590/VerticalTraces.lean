import Mathlib

open Set

namespace M1590
set_option autoImplicit false
set_option warningAsError true
universe u v

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- A closed union of all members not containing x gives an open
neighborhood meeting only members which contain x. -/
theorem local_finite_of_closed_unions (F : I → Set X)
    (hclosed : ∀ A : Set I, IsClosed (⋃ i ∈ A, F i))
    (hpoint : ∀ x : X, {i | x ∈ F i}.Finite) :
    ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      {i | (F i ∩ V).Nonempty}.Finite := by
  intro x
  let A : Set I := {i | x ∉ F i}
  let V : Set X := (⋃ i ∈ A, F i)ᶜ
  have hV : IsOpen V := (hclosed A).isOpen_compl
  have hx : x ∈ V := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨hiA,hix⟩ := mem_iUnion.mp hi
    exact hiA hix
  refine ⟨V,hV,hx,(hpoint x).subset ?_⟩
  intro i hi
  obtain ⟨z,hzF,hzV⟩ := hi
  by_contra h
  exact hzV (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hzF⟩⟩)

def Core (F : I → Set X) (x : X) : Set X :=
  {z | ∀ i, x ∈ F i → z ∈ F i}

theorem core_closed (F : I → Set X) (hF : ∀ i, IsClosed (F i))
    (x : X) : IsClosed (Core F x) := by
  have he : Core F x = ⋂ i : {i // x ∈ F i}, F i.val := by
    ext z
    simp only [Core, mem_setOf_eq, mem_iInter]
    constructor
    · intro h i
      exact h i.val i.property
    · intro h i hi
      exact h ⟨i,hi⟩
  rw [he]
  exact isClosed_iInter (fun i => hF i.val)

/-- A family that approximates a compact carrier from outside at x
recovers a compact core, without requiring that every member contain
the original carrier. -/
theorem core_subset [T1Space X] (F : I → Set X) (x : X) (C : Set X)
    (happrox : ∀ U : Set X, IsOpen U → C ⊆ U →
      ∃ i, x ∈ F i ∧ F i ⊆ U) :
    Core F x ⊆ C := by
  classical
  intro z hz
  by_contra h
  have hC : C ⊆ ({z} : Set X)ᶜ := by
    intro y hy
    intro he
    exact h ((mem_singleton_iff.mp he) ▸ hy)
  obtain ⟨i,hi,hsub⟩ := happrox {z}ᶜ isClosed_singleton.isOpen_compl hC
  exact hsub (hz i hi) (mem_singleton z)

theorem core_compact [T1Space X] (F : I → Set X) (hF : ∀ i, IsClosed (F i))
    (x : X) (C : Set X) (hC : IsCompact C)
    (happrox : ∀ U : Set X, IsOpen U → C ⊆ U →
      ∃ i, x ∈ F i ∧ F i ⊆ U) : IsCompact (Core F x) :=
  hC.of_isClosed_subset (core_closed F hF x) (core_subset F x C happrox)

/-- One compact cover extracts finitely many restrictions; one more
outer approximation removes all points outside the compact carrier. -/
theorem core_finite_recovery (F : I → Set X) (hF : ∀ i, IsClosed (F i))
    (x : X) (C U : Set X) (hC : IsCompact C) (hU : IsOpen U)
    (hcore : Core F x ⊆ U)
    (happrox : ∀ V : Set X, IsOpen V → C ⊆ V →
      ∃ i, x ∈ F i ∧ F i ⊆ V) :
    ∃ s : Finset I, (∀ i ∈ s, x ∈ F i) ∧ (⋂ i ∈ s, F i) ⊆ U := by
  classical
  let J := {i : I // x ∈ F i}
  let G : J → Set X := fun i => (F i.val)ᶜ
  have hG : ∀ i, IsOpen (G i) := fun i => (hF i.val).isOpen_compl
  have hcov : C \ U ⊆ ⋃ i, G i := by
    intro z hz
    have hn : z ∉ Core F x := fun h => hz.2 (hcore h)
    change ¬ (∀ i, x ∈ F i → z ∈ F i) at hn
    push_neg at hn
    obtain ⟨i,hix,hiz⟩ := hn
    exact mem_iUnion.mpr ⟨⟨i,hix⟩,hiz⟩
  obtain ⟨t,ht⟩ := (hC.diff hU).elim_finite_subcover G hG hcov
  let s : Finset I := t.image Subtype.val
  let H : Set X := ⋂ i ∈ s, F i
  have hH : IsClosed H := isClosed_iInter (fun i => isClosed_iInter (fun _ => hF i))
  have hx : ∀ i ∈ s, x ∈ F i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  have hCU : C ⊆ U ∪ Hᶜ := by
    intro z hz
    by_cases h : z ∈ U
    · exact Or.inl h
    · right
      intro hzh
      obtain ⟨i,hi⟩ := mem_iUnion.mp (ht ⟨hz,h⟩)
      obtain ⟨hit,hiz⟩ := mem_iUnion.mp hi
      exact hiz (mem_iInter.mp (mem_iInter.mp hzh i.val)
        (Finset.mem_image.mpr ⟨i,hit,rfl⟩))
  obtain ⟨i,hix,hi⟩ := happrox (U ∪ Hᶜ) (hU.union hH.isOpen_compl) hCU
  refine ⟨insert i s,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hix
    · exact hx j hj
  · intro z hz
    have hzi : z ∈ F i := mem_iInter.mp (mem_iInter.mp hz i) (Finset.mem_insert_self _ _)
    rcases hi hzi with hzU | hzH
    · exact hzU
    · exfalso
      apply hzH
      exact mem_iInter.mpr (fun j => mem_iInter.mpr (fun hj =>
        mem_iInter.mp (mem_iInter.mp hz j) (Finset.mem_insert_of_mem hj)))

#print axioms local_finite_of_closed_unions
#print axioms core_closed
#print axioms core_subset
#print axioms core_compact
#print axioms core_finite_recovery
end M1590
