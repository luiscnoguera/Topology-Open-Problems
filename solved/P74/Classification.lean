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


namespace LeanCompletionP62
open Set Topology FunctionCertificates
set_option autoImplicit false
set_option warningAsError true
universe u

/-- An injective copy of the actual two-point Sierpinski subspace,
with open traces exactly empty, {false}, and univ. -/
def ContainsSierpinski (Z : Type u) [TopologicalSpace Z] : Prop :=
  ∃ f : Bool → Z, Function.Injective f ∧
    ∀ U : Set Bool, (true∈U → false∈U) ↔
      ∃ W : Set Z, IsOpen W ∧ f ⁻¹' W = U

theorem contains_iff_pair (Z : Type u) [TopologicalSpace Z] :
    ContainsSierpinski Z ↔ SierpinskiPair Z := by
  constructor
  · rintro ⟨f,_,hf⟩
    refine ⟨f false,f true,?_,?_⟩
    · intro W hW hq
      exact (hf (f ⁻¹' W)).mpr ⟨W,hW,rfl⟩ hq
    · obtain ⟨W,hW,hEq⟩ := (hf {false}).mp (by simp)
      refine ⟨W,hW,?_,?_⟩
      · change false ∈ f ⁻¹' W
        rw [hEq]
        exact mem_singleton _
      · change true ∉ f ⁻¹' W
        rw [hEq]
        simp
  · rintro ⟨p,q,hpq,W,hW,hp,hq⟩
    have hne : p≠q := fun he => hq (he ▸ hp)
    let f : Bool → Z := fun b => if b then q else p
    refine ⟨f,?_,?_⟩
    · intro a b he
      cases a <;> cases b <;> simp [f,hne,hne.symm] at he ⊢
    · intro U
      constructor
      · intro h
        by_cases ht : true∈U
        · have hf := h ht
          refine ⟨univ,isOpen_univ,?_⟩
          ext b
          cases b <;> simp [hf,ht]
        · by_cases hf : false∈U
          · refine ⟨W,hW,?_⟩
            ext b
            cases b <;> simp [f,hp,hq,hf,ht]
          · refine ⟨∅,isOpen_empty,?_⟩
            ext b
            cases b <;> simp [hf,ht]
      · rintro ⟨V,hV,rfl⟩ ht
        exact hpq V hV ht

def UniversalDetector (Z : Type u) [TopologicalSpace Z] : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y], coTopology Y Z = isTopology Y Z → Consonant Y

def Alexandrov (Z : Type u) [TopologicalSpace Z] : Prop :=
  ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z∈U ∧
    ∀ V : Set Z, IsOpen V → z∈V → U⊆V

/-- Printed p.18 Q8: no local finiteness assumption is needed. -/
theorem P62_book (Z : Type u) [TopologicalSpace Z] :
    UniversalDetector Z ↔ ContainsSierpinski Z :=
  P74.consonanceDetectors.trans (contains_iff_pair Z).symm

/-- Printed Q8, Alexandrov clause: the one-point space already refutes
the unrestricted assertion, with the dissonant witness constructed in P74. -/
theorem P63_book :
    ∃ (Z : Type) (_ : TopologicalSpace Z), Alexandrov Z ∧ ¬ UniversalDetector Z := by
  refine ⟨Unit,inferInstance,?_,?_⟩
  · intro z
    refine ⟨univ,isOpen_univ,mem_univ z,?_⟩
    intro V _ hz x _
    have he : x=z := Subsingleton.elim _ _
    rw [he]
    exact hz
  · intro h
    obtain ⟨p,q,_,W,_,hp,hq⟩ := P74.consonanceDetectors.mp h
    have he : p=q := Subsingleton.elim _ _
    exact hq (he ▸ hp)

#print axioms contains_iff_pair
#print axioms P62_book
#print axioms P63_book
end LeanCompletionP62
