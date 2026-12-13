import Witness
import Transfer

open Set FunctionCertificates FunctionCertificates.Concordance HarmonicTransfer
namespace P74
universe u
variable {Z : Type u} [TopologicalSpace Z]

def harmonic (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z] : Prop :=
  coTopology Y Z = isTopology Y Z ∧ Concordant Y Z

theorem classification :
    (∀ (Y : Type u) [TopologicalSpace Y], harmonic Y Z → Consonant Y) ↔
      SierpinskiPair Z := by
  obtain ⟨X,t,h⟩ := DissonantProjection.witness.{u}
  exact P74_universal_detection h

theorem consonanceDetectors :
    (∀ (Y : Type u) [TopologicalSpace Y],
      coTopology Y Z = isTopology Y Z → Consonant Y) ↔ SierpinskiPair Z := by
  obtain ⟨X,t,h⟩ := DissonantProjection.witness.{u}
  exact universal_detector_characterization h

theorem anchored {Y : Type u} [TopologicalSpace Y] (b : Y)
    (hb : ∀ U : Set Y, IsOpen U → b ∈ U → U = univ) :
    (harmonic Y Z → Consonant Y) ↔ Consonant Y ∨ SierpinskiPair Z := by
  constructor
  · intro h
    exact or_iff_not_imp_right.mpr fun hn => h (generic_harmonic b hb hn)
  · rintro (h | h) hh
    · exact h
    · exact classification.mpr h Y hh

theorem singleTest :
    ∃ (Y : Type u) (_ : TopologicalSpace Y), ¬ Consonant Y ∧
      ∀ (T : Type u) [TopologicalSpace T], harmonic Y T ↔ ¬ SierpinskiPair T := by
  obtain ⟨X,t,h⟩ := DissonantProjection.witness.{u}
  let Y := GenericExtension.Space X
  have hn : ¬ Consonant Y :=
    fun hy => h (consonant_open_embedding GenericExtension.add GenericExtension.add_embedding hy)
  refine ⟨Y,inferInstance,hn,fun T _ => ⟨?_,generic_harmonic GenericExtension.point GenericExtension.generic⟩⟩
  exact fun hh hp => hn (classification.mpr hp Y hh)

#print axioms DissonantProjection.liftFull
#print axioms DissonantProjection.finiteCompact
#print axioms DissonantProjection.smallExclusions
#print axioms DissonantProjection.missingFiber
#print axioms DissonantProjection.dissonant
#print axioms DissonantProjection.witness
#print axioms HarmonicTransfer.generic_eval_membership
#print axioms HarmonicTransfer.generic_harmonic
#print axioms HarmonicTransfer.P74_universal_detection
#print axioms classification
#print axioms consonanceDetectors
#print axioms anchored
#print axioms singleTest
end P74
