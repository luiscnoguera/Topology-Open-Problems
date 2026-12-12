import Mathlib

namespace StarFiberRefinement
open Set Filter Topology
universe u v w
variable {X : Type u} {Y : Type v} {I : Type w}
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Closed maps retain finite fiber-cover witnesses as actual saturated open
neighborhoods. The locally finite base refinement then lifts with finite
multiplicity, without requiring compact fibers. -/
theorem closed_fiber_refinement [ParacompactSpace Y] (f : X → Y)
    (hf : Continuous f) (hc : IsClosedMap f) (W : I → Set X)
    (hW : ∀ i, IsOpen (W i)) (F : Y → Finset I)
    (hF : ∀ y x, f x = y → ∃ i ∈ F y, x ∈ W i) :
    ∃ R : (Σ y : Y, {i // i ∈ F y}) → Set X,
      (∀ j, IsOpen (R j)) ∧ (⋃ j, R j) = univ ∧ LocallyFinite R ∧
      ∀ j, R j ⊆ W j.2 := by
  classical
  let B (y : Y) : Set X := ⋃ i : {i // i ∈ F y}, W i
  let O (y : Y) : Set Y := (f '' (B y)ᶜ)ᶜ
  have hBo : ∀ y, IsOpen (B y) := fun y => isOpen_iUnion fun i => hW i
  have hOo : ∀ y, IsOpen (O y) :=
    fun y => (hc _ (hBo y).isClosed_compl).isOpen_compl
  have hOy : ∀ y, y ∈ O y := by
    intro y
    rintro ⟨x,hx,hxy⟩
    obtain ⟨i,hi,hxi⟩ := hF y x hxy
    exact hx (mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩)
  have hOc : (⋃ y, O y) = univ :=
    eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y,hOy y⟩
  obtain ⟨V,hVo,hVc,hVl,hVsub⟩ := precise_refinement O hOo hOc
  let R (j : Σ y : Y, {i // i ∈ F y}) : Set X := f ⁻¹' V j.1 ∩ W j.2
  refine ⟨R,fun j => ((hVo j.1).preimage hf).inter (hW j.2),?_,?_,fun j => inter_subset_right⟩
  · apply eq_univ_of_forall
    intro x
    have hx : f x ∈ ⋃ y, V y := by rw [hVc]; trivial
    obtain ⟨y,hy⟩ := mem_iUnion.mp hx
    have hB : x ∈ B y := by
      by_contra h
      exact (hVsub y hy) ⟨x,h,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hB
    exact mem_iUnion.mpr ⟨⟨y,i⟩,hy,hi⟩
  · intro x
    obtain ⟨N,hNx,hNfin⟩ := hVl (f x)
    let J := {y : Y // (V y ∩ N).Nonempty}
    letI : Fintype J := hNfin.fintype
    let e : (Σ y : J, {i // i ∈ F y.1}) → (Σ y : Y, {i // i ∈ F y}) :=
      fun j => ⟨j.1.1,j.2⟩
    refine ⟨f ⁻¹' N,hf.continuousAt hNx,(Set.finite_range e).subset ?_⟩
    rintro ⟨y,i⟩ ⟨z,hz,hzN⟩
    exact ⟨⟨⟨y,⟨f z,hz.1,hzN⟩⟩,i⟩,rfl⟩

/-- A finite cover of each fiber by arbitrary members of an open family is
equivalent to such a fiber having a finite witness in the restricted family.
This projection identity also supplies the saturated-neighborhood step. -/
theorem saturated_tube (f : X → Y) (hc : IsClosedMap f) (B : Set X)
    (hB : IsOpen B) (y : Y) (hy : f ⁻¹' {y} ⊆ B) :
    ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ f ⁻¹' O ⊆ B := by
  refine ⟨(f '' Bᶜ)ᶜ,(hc _ hB.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    exact hx (hy hxy)
  · intro x hx
    by_contra h
    exact hx ⟨x,h,rfl⟩

#print axioms closed_fiber_refinement
#print axioms saturated_tube
end StarFiberRefinement
