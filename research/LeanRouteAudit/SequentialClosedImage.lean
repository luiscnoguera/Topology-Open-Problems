import P91P92WeakBases
import NetworkRecovery

open Set Filter Topology WeakBaseTransfer
namespace SequentialClosedImage
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Countable weak bases give sequentiality; no separation axiom is needed. -/
theorem sequential_of_countableWeakBase (B : CountableWeakBase X) : SequentialSpace X := by
  constructor
  intro A hA
  apply isOpen_compl_iff.mp
  apply (B.open_iff Aᶜ).mpr
  intro x hx
  apply countable_test_of_no_sequence B x A
  rintro ⟨g, hg, hconv⟩
  exact hx (hA hg hconv)

/-- This is the exact compact-closed test used by the network bridge. -/
theorem kClosedTest_of_sequential [SequentialSpace X] : NetworkRecovery.KClosedTest X := by
  intro S hS
  apply IsSeqClosed.isClosed
  intro g x hg hconv
  let K := insert x (range g)
  obtain ⟨C, hC, he⟩ := hS K hconv.isCompact_insert_range
  have hkg (n : ℕ) : g n ∈ K := mem_insert_of_mem _ ⟨n, rfl⟩
  have hxK : x ∈ K := mem_insert _ _
  have hgC : ∀ n, g n ∈ C := by
    intro n
    have h : g n ∈ S ∩ K := ⟨hg n, hkg n⟩
    rw [he] at h
    exact h.1
  have hxC := hC.mem_of_tendsto hconv (Eventually.of_forall hgC)
  have h : x ∈ C ∩ K := ⟨hxC, hxK⟩
  rw [← he] at h
  exact h.1

/-- The compact test component of the reverse direction of P86.
The sigma-HCP network input in the book is separate published mathematics. -/
theorem closed_image_kClosedTest (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hc : IsClosedMap f) (hs : Function.Surjective f) :
    NetworkRecovery.KClosedTest Y := by
  letI : SequentialSpace X := sequential_of_countableWeakBase B
  letI : SequentialSpace Y := (hc.isQuotientMap hf hs).sequentialSpace
  exact kClosedTest_of_sequential

#print axioms sequential_of_countableWeakBase
#print axioms kClosedTest_of_sequential
#print axioms closed_image_kClosedTest
end SequentialClosedImage
