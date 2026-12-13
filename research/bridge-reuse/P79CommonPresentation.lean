import P80ReturnPatches
import P81RectangleTransfers

open Set TopologicalSpace TestSpaceCertificates DirectSplitting FunctionCertificates
namespace HarmonicCertificate
variable (X : Type) [TopologicalSpace X]

structure Presentation where
  source : Type
  topology : TopologicalSpace source
  regular : @RegularSpace source topology
  localCompact : @LocallyCompactSpace source topology
  map : source → X
  returns : @P80Return.QReturn X source _ topology map
  rectangles : @P81Rect.QRect X source _ topology map

theorem P79_common_presentation :
    coTopology X ℝ = Natural (Concrete X ℝ) ↔ Nonempty (Presentation X) := by
  constructor
  · intro he
    have h₁ : coTopology X ℝ = isTopology X ℝ :=
      le_antisymm (he.symm ▸ P81Rect.natural_le_isbell (X := X)) is_finer_co
    have h₂ : isTopology X ℝ = Natural (Concrete X ℝ) := h₁.symm.trans he
    have hs : Function.Surjective (P80Return.Labels.val : P80Return.Labels X → X) :=
      fun x => ⟨⟨x⟩,rfl⟩
    exact ⟨⟨P80Return.Labels X,inferInstance,inferInstance,inferInstance,
      P80Return.Labels.val,
      P80Return.discrete_source (P80Return.generators_of_compresses (compresses_iff_topologies.mpr h₁)),
      P81Rect.qrect_of_discrete _ hs h₂⟩⟩
  · rintro ⟨C⟩
    letI := C.topology
    have h₁ := compresses_iff_topologies.mp
      (P80Return.compresses_of_generators (P80Return.generators_of_qreturn C.map C.returns))
    exact h₁.trans (P81Rect.concordance_of_qrect C.map C.rectangles)

#print axioms P79_common_presentation
end HarmonicCertificate
