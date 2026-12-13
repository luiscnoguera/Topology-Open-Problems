import Mathlib
open Set

theorem projectionTrace {I Z : Type*} [TopologicalSpace I] [TopologicalSpace Z]
    [T2Space Z] {B : Set (I × Z)} (hB : IsCompact B) :
    IsClosed (Prod.snd '' B) := by
  exact IsCompact.isClosed (IsCompact.image hB continuous_snd)

theorem closedCarrierTrace {X : Type*} [TopologicalSpace X] [T2Space X]
    {K D : Set X} (hK : IsCompact K) (hD : IsClosed D) :
    IsClosed (K ∩ D) := by
  exact IsClosed.inter hK.isClosed hD

theorem meshFragment {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [T2Space Y] {f : M → Y} {L : Set M} (hf : Continuous f) (hL : IsCompact L) :
    IsClosed (f '' L) := by
  exact IsCompact.isClosed (IsCompact.image hL hf)

theorem cofinalParameter {I Z : Type*} [LinearOrder I] [Nonempty I]
    [TopologicalSpace I] [CompactIccSpace I] [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] (hb : ∀ S : Set I, S.Countable → BddAbove S)
    (ht : ∀ (A : Set Z) (z : Z), z ∈ closure A →
      ∃ C ⊆ A, C.Countable ∧ z ∈ closure C)
    (R : Set (I × Z)) (hr : IsClosed R)
    (hu : ∀ i : I, ∃ j ≥ i, ∃ z, (j,z) ∈ R) :
    ∃ z : Z, ∀ i : I, ∃ j ≥ i, (j,z) ∈ R := by
  let A : I → Set Z := fun i => {z | ∃ j ≥ i, (j,z) ∈ R}
  have hm : Antitone A := by
    intro i j hij z hz
    obtain ⟨k,hk,h⟩ := hz
    exact ⟨k,hij.trans hk,h⟩
  have hn (i : I) : (closure (A i)).Nonempty := by
    obtain ⟨j,hj,z,h⟩ := hu i
    exact ⟨z, subset_closure (show z ∈ A i from ⟨j,hj,h⟩)⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i => closure (A i)) (fun i j => ⟨max i j, closure_mono (hm (le_max_left i j)),
      closure_mono (hm (le_max_right i j))⟩) hn
    (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  refine ⟨z, fun i => ?_⟩
  obtain ⟨C,hC,hcount,hcl⟩ := ht (A i) z (mem_iInter.mp hz i)
  have hw : ∀ c : C, ∃ j ≥ i, (j,c.val) ∈ R := fun c => hC c.property
  choose f hf hg using hw
  letI := hcount.to_subtype
  obtain ⟨b,hb'⟩ := hb (range f) (countable_range f)
  have hc : IsCompact ((Icc i b ×ˢ (univ : Set Z)) ∩ R) :=
    (isCompact_Icc.prod isCompact_univ).inter_right hr
  have hs : C ⊆ Prod.snd '' ((Icc i b ×ˢ (univ : Set Z)) ∩ R) := by
    intro x hx
    let c : C := ⟨x,hx⟩
    exact ⟨(f c,x), ⟨⟨⟨hf c,hb' (mem_range_self c)⟩,mem_univ _⟩,hg c⟩,rfl⟩
  obtain ⟨⟨j,w⟩,⟨⟨hj,_⟩,hw'⟩,he⟩ := closure_minimal hs (projectionTrace hc) hcl
  change w = z at he
  exact ⟨j,hj.1,he ▸ hw'⟩

#print axioms projectionTrace
#print axioms closedCarrierTrace
#print axioms meshFragment
#print axioms cofinalParameter

/-- On a patch covered by two labels, the star of an exclusive point
stays in its label if no third label meets both. -/
theorem noTriangleStar {X : Type*} (P : Set (Set X)) (A B L : Set X)
    (hc : L ⊆ A ∪ B)
    (ht : ∀ C ∈ P, C ≠ A → C ≠ B → (C ∩ A).Nonempty → Disjoint C B)
    {y : X} (ha : y ∈ A) (hb : y ∉ B) :
    L ∩ ⋃₀ {C ∈ P | y ∈ C} ⊆ A := by
  rintro z ⟨hz,hs⟩
  obtain ⟨C,⟨hp,hy⟩,hzc⟩ := mem_sUnion.mp hs
  by_cases he : C = A
  · exact he ▸ hzc
  have hn : C ≠ B := fun h => hb (h ▸ hy)
  exact (hc hz).resolve_right (Set.disjoint_left.mp (ht C hp he hn ⟨y,hy,ha⟩) hzc)

#print axioms noTriangleStar
