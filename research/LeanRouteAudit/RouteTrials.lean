import P82P83NetworkCompression
import P91P92WeakBases
import P92FiniteLiftCompression
import RelationalCertificates
import ClassRecovery
import TargetRecovery
import CompactWeakBaseRecovery
import IsolatedLiftRecovery

open Set Topology
namespace RouteTrials
universe u v

/-- Positive exact bridge plus a negative control on the scope of P83. -/
theorem P83_same_closure {X : Type u} [TopologicalSpace X]
    (P : Set (Set X)) (hP : NetworkCompression.KNetwork P)
    (shrink : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U)
    (_original : ∀ x : X, {A ∈ P | x ∈ A}.Countable)
    (actual : ∀ x : X, {A ∈ closure '' P | x ∈ A}.Countable) :
    ∃ Q : Set (Set X), NetworkCompression.CSStar Q ∧ ∀ x : X, {A ∈ Q | x ∈ A}.Countable := by
  fail_if_success exact NetworkCompression.closure_compression P hP shrink _original
  exact NetworkCompression.closure_compression P hP shrink actual

/-- A finite-boundary certificate must belong to f, not to an unrelated g. -/
theorem P92_same_map {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (B : WeakBaseTransfer.CountableWeakBase X) (f g : X → Y)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (_wrong : ∀ y, (WeakBaseTransfer.boundaryFiber g y).Finite)
    (actual : ∀ y, (WeakBaseTransfer.boundaryFiber f y).Finite) :
    Nonempty (WeakBaseTransfer.CountableWeakBase Y) := by
  fail_if_success exact ⟨WeakBaseTransfer.quotientWeakBase B f hq _wrong⟩
  exact ⟨WeakBaseTransfer.quotientWeakBase B f hq actual⟩

open FunctionCertificates FunctionCertificates.Concordance in
/-- Recover a consonant domain from the harmonic equality and an observed path.
This is the completely regular domain case, not the written T0 extension. -/
theorem P74_harmonic_path {X Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Z] [CompletelyRegularSpace X]
    (harmonic : coTopology X Z = splitTopology X Z)
    (gamma : ℝ → Z) (hg : Continuous gamma)
    (W : Set Z) (hW : IsOpen W) (h1 : gamma 1 ∈ W) (h0 : gamma 0 ∉ W) :
    Consonant X := by
  have hle : splitTopology X Z ≤ isTopology X Z := split_finest _ isbell_splitting
  have he : coTopology X Z = isTopology X Z :=
    le_antisymm (harmonic.symm ▸ hle) is_finer_co
  exact (path_domain_detector gamma hg W hW h1 h0).mp he

#print axioms P83_same_closure
#print axioms P92_same_map
#print axioms P74_harmonic_path
#print axioms NetworkCompression.compact_label_codes
#print axioms NetworkCompression.code_unique
#print axioms WeakBaseTransfer.all_weak_bases_iff_compactFrechet
#print axioms CompactWeakBaseRecovery.closedRestriction
#print axioms ClassRecovery.P58_book
#print axioms ClassRecovery.P59_book
#print axioms FiniteLiftCompression.finiteLiftWeakBase
#print axioms IsolatedLiftRecovery.isolated_fiber_weak_base
#print axioms TargetRecovery.natural_quotient
#print axioms FunctionCertificates.ConcordanceExample.P68_T1_obstruction
#print axioms FunctionCertificates.ConcordanceExample.P77_metric_retract
end RouteTrials
