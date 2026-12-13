import Core
import Components

open Set Topology TopologicalSpace FunctionCertificates FunctionCertificates.Concordance
open MetricPathDetectors

namespace P76OpenPaths
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

/-- P74's evaluation rectangles glue on open pieces; no claim is made
when these pieces are only closed or form a non-open partition. -/
theorem harmonic_open_chain_cover (P : Set (Set X))
    (ho : ∀ A ∈ P, IsOpen A) (hc : ⋃₀ P = (univ : Set X))
    (hchain : ∀ A ∈ P, ∃ b : A, RealChain b)
    (hn : ¬ DetectingPath Z) :
    coTopology X Z = isTopology X Z ∧ Concordant X Z := by
  classical
  have hex (A : P) : ∃ b : A.val, RealChain b := hchain A.val A.property
  choose b hb using hex
  have hmem (A : P) (f : C(X,Z)) (W : Set Z) (hW : IsOpen W)
      (x : A.val) : f x.val ∈ W ↔ f (b A).val ∈ W := by
    let g : C(A.val,Z) := ⟨fun x => f x.val, f.continuous.comp continuous_subtype_val⟩
    exact chain_membership (b A) (hb A) hn g W hW x
  have he : @Continuous (C(X,Z) × X) Z
      (@instTopologicalSpaceProd _ _ (coTopology X Z) inferInstance)
      inferInstance (fun z => z.1 z.2) := by
    letI : TopologicalSpace C(X,Z) := coTopology X Z
    apply continuous_def.mpr
    intro W hW
    have eq : (fun z : C(X,Z) × X => z.1 z.2) ⁻¹' W =
        ⋃ A : P, coTest {(b A).val} W ×ˢ A.val := by
      ext z
      constructor
      · intro hz
        have hzP : z.2 ∈ ⋃₀ P := hc.symm ▸ mem_univ z.2
        obtain ⟨A,hA,hzA⟩ := mem_sUnion.mp hzP
        let a : P := ⟨A,hA⟩
        apply mem_iUnion.mpr
        refine ⟨a,?_,hzA⟩
        intro x hx
        rw [mem_singleton_iff.mp hx]
        exact (hmem a z.1 W hW ⟨z.2,hzA⟩).mp hz
      · intro hz
        obtain ⟨A,hzA⟩ := mem_iUnion.mp hz
        exact (hmem A z.1 W hW ⟨z.2,hzA.2⟩).mpr
          (hzA.1 (mem_singleton (b A).val))
    rw [eq]
    apply isOpen_iUnion
    intro A
    have htest : IsOpen (coTest {(b A).val} W) :=
      isOpen_generateFrom_of_mem ⟨_,W,isCompact_singleton,hW,rfl⟩
    exact htest.prod (ho A.val A.property)
  have h1 : splitTopology X Z ≤ isTopology X Z := split_finest _ isbell_splitting
  have h2 : isTopology X Z ≤ coTopology X Z := is_finer_co
  have h3 : coTopology X Z ≤ splitTopology X Z := split_le_conjoining _ he
  exact ⟨le_antisymm (h3.trans h1) h2,le_antisymm (h2.trans h3) h1⟩

theorem individual_open_chain_cover [CompletelyRegularSpace X]
    (P : Set (Set X)) (ho : ∀ A ∈ P, IsOpen A)
    (hc : ⋃₀ P = (univ : Set X)) (hchain : ∀ A ∈ P, ∃ b : A, RealChain b) :
    ((coTopology X Z = isTopology X Z → Consonant X) ↔
      Consonant X ∨ DetectingPath Z) := by
  constructor
  · intro h
    by_cases hz : DetectingPath Z
    · exact Or.inr hz
    · exact Or.inl (h (harmonic_open_chain_cover P ho hc hchain hz).1)
  · intro h he
    rcases h with hx | hz
    · exact hx
    · exact (detecting_sufficient hz).mp he

#print axioms harmonic_open_chain_cover
#print axioms individual_open_chain_cover

end P76OpenPaths

namespace P76EmptyCases
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

theorem empty_domain [IsEmpty X] : coTopology X Z = isTopology X Z := by
  apply compresses_iff_topologies.mp
  intro H _ W _ f _ hf
  refine ⟨∅,by simp,?_⟩
  intro g _ _
  have he : g ⁻¹' W = f ⁻¹' W := by
    ext x
    exact isEmptyElim x
  rwa [he]

theorem empty_target [IsEmpty Z] : coTopology X Z = isTopology X Z := by
  apply compresses_iff_topologies.mp
  intro H _ W _ f _ hf
  refine ⟨∅,by simp,?_⟩
  intro g _ _
  have he : g ⁻¹' W = f ⁻¹' W := by
    ext x
    exact isEmptyElim (f x)
  rwa [he]

#print axioms empty_domain
#print axioms empty_target
end P76EmptyCases
