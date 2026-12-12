import P56P57Certificates
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.CompactOpen

namespace CompactParameterRecovery
open Set Filter Topology TestSpaceCertificates
universe u
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Compact parameter joint continuity, without assuming local compactness of Y.
A compact bad-set projection is checked on every compact Hausdorff probe of Y. -/
theorem compact_parameter_joint [CompactlyGeneratedSpace Y]
    {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (g : S → C(Y,Z)) (hg : Continuous g) :
    Continuous (fun p : S × Y => g p.1 p.2) := by
  classical
  apply continuous_def.mpr
  intro W hW
  apply open_of_local (inferInstance : TopologicalSpace (S × Y))
  rintro ⟨s,y⟩ hsy
  have hO : IsOpen {t : S | g t y ∈ W} :=
    hW.preimage ((continuous_eval_const y).comp hg)
  obtain ⟨L,hLn,hLc,hLs⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hsy)
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hLc.isCompact
  let B : Set Y := {z | ∃ t : L, g t z ∉ W}
  have hB : IsClosed B := by
    apply CompactlyGeneratedSpace.isClosed'
    intro K _ _ _ h hh
    let H : C(K,Y) := ⟨h,hh⟩
    have hR : Continuous (fun t : L => (g t).comp H) :=
      (ContinuousMap.continuous_precomp H).comp (hg.comp continuous_subtype_val)
    have hE : Continuous (fun p : L × K => g p.1 (h p.2)) :=
      continuous_eval.comp ((hR.comp continuous_fst).prodMk continuous_snd)
    have hEq : h ⁻¹' B =
        Prod.snd '' ((fun p : L × K => g p.1 (h p.2)) ⁻¹' Wᶜ) := by
      ext k
      constructor
      · rintro ⟨t,ht⟩
        exact ⟨(t,k),ht,rfl⟩
      · rintro ⟨⟨t,k'⟩,ht,rfl⟩
        exact ⟨t,ht⟩
    rw [hEq]
    exact isClosedMap_snd_of_compactSpace _ (hW.isClosed_compl.preimage hE)
  refine ⟨interior L ×ˢ Bᶜ,isOpen_interior.prod hB.isOpen_compl,⟨?_,?_⟩,?_⟩
  · exact mem_interior_iff_mem_nhds.mpr hLn
  · rintro ⟨t,ht⟩
    exact ht (hLs t.property)
  · rintro ⟨t,z⟩ ⟨ht,hz⟩
    by_contra hn
    exact hz ⟨⟨t,interior_subset ht⟩,hn⟩

/-- If the compact-open function space itself is compactly generated, the
compact-parameter test recovers exactly the greatest splitting topology.
This is a book-level statement about actual continuous maps. -/
theorem compactly_generated_natural_eq [CompactlyGeneratedSpace Y]
    [CompactlyGeneratedSpace C(Y,Z)] (U : Set C(Y,Z)) :
    (Greatest (Concrete Y Z) (univ : Set (Labelled C(Y,Z)))).IsOpen U ↔ IsOpen U := by
  constructor
  · intro h
    apply CompactlyGeneratedSpace.isOpen'
    intro S tS _ _ g hg
    let a : Labelled C(Y,Z) := ⟨S,tS,g⟩
    have hj : Joint Y Z a := compact_parameter_joint g hg
    exact h a (mem_univ _) ((concrete_RC_iff Y Z a).mpr hj)
  · intro h a _ hr
    letI : TopologicalSpace a.carrier := a.topology
    have hj := (concrete_RC_iff Y Z a).mp hr
    have hc : Continuous a.label :=
      ContinuousMap.continuous_of_continuous_uncurry a.label hj
    exact h.preimage hc

theorem sequential_function_space_natural_eq [CompactlyGeneratedSpace Y]
    [SequentialSpace C(Y,Z)] (U : Set C(Y,Z)) :
    (Greatest (Concrete Y Z) (univ : Set (Labelled C(Y,Z)))).IsOpen U ↔ IsOpen U :=
  compactly_generated_natural_eq U

#print axioms compact_parameter_joint
#print axioms compactly_generated_natural_eq
#print axioms sequential_function_space_natural_eq
end CompactParameterRecovery
