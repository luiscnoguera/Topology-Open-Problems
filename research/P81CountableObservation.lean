import Mathlib.Data.Set.Countable
import Mathlib.Topology.Homeomorph.Lemmas

namespace P81CountableObservation

/-- Witness packets can be collected into one countable subfamily
without losing any of the countably many tests. -/
theorem common_countable_packet {F : Type*} (B : Set F)
    (Test : ℕ → Set F → Prop)
    (mono : ∀ n ⦃S T⦄, S ⊆ T → Test n S → Test n T)
    (h : ∀ n, ∃ S ⊆ B, S.Countable ∧ Test n S) :
    ∃ S ⊆ B, S.Countable ∧ ∀ n, Test n S := by
  classical
  choose s sb sc st using h
  exact ⟨⋃ n, s n, Set.iUnion_subset sb, Set.countable_iUnion sc,
    fun n => mono n (Set.subset_iUnion s n) (st n)⟩

/-- A neighborhood test for a single center only needs countable families
if the first topology admits countable extraction at that center. -/
theorem countable_closure_test {F : Type*} (t s : TopologicalSpace F) (o : F)
    (extract : ∀ B : Set F, o ∈ @closure F t B →
      ∃ A ⊆ B, A.Countable ∧ o ∈ @closure F t A)
    (compare : ∀ A : Set F, A.Countable →
      o ∈ @closure F t A → o ∈ @closure F s A) :
    ∀ B : Set F, o ∈ @closure F t B → o ∈ @closure F s B := by
  intro B hb
  obtain ⟨A, hAB, hc, ha⟩ := extract B hb
  letI : TopologicalSpace F := s
  exact closure_mono hAB (compare A hc ha)

end P81CountableObservation

#print axioms P81CountableObservation.common_countable_packet
#print axioms P81CountableObservation.countable_closure_test
