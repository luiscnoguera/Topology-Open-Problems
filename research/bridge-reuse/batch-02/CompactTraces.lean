import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Constructions
import Mathlib.Data.Set.Countable
open Set
namespace BridgeReuseBatch02

theorem countable_trace_layer_replay {X : Type*} (N : Set (Set X)) (K : Set X)
    (h : {A | A ∈ N ∧ (A ∩ K).Nonempty}.Finite) :
    ((fun A => A ∩ K) '' {A | A ∈ N ∧ (A ∩ K).Nonempty}).Countable := by
  exact Finite.countable (Finite.image (fun A => A ∩ K) h)

theorem countable_live_compact_traces {X : Type*} (N : ℕ → Set (Set X)) (K : Set X)
    (h : ∀ n, {A | A ∈ N n ∧ (A ∩ K).Nonempty}.Finite) :
    {B | B.Nonempty ∧ ∃ A ∈ ⋃ n, N n, B = A ∩ K}.Countable := by
  apply (Set.countable_iUnion fun n => (h n).countable.image fun A => A ∩ K).mono
  rintro B ⟨hB, A, hA, rfl⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hA
  exact mem_iUnion.mpr ⟨n, ⟨A, ⟨hn, hB⟩, rfl⟩⟩

theorem isGDelta_of_countably_closed_local_pieces {X : Type*} [TopologicalSpace X]
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n)) (cover : ⋃ n, C n = univ)
    (S : Set X) (hS : ∀ n, IsGδ (((↑) : C n → X) ⁻¹' S)) :
    IsGδ S := by
  classical
  choose W ho he using fun n => (hS n).eq_iInter_nat
  let G : ℕ × ℕ → Set X := fun p => (((↑) : C p.1 → X) '' (W p.1 p.2)ᶜ)ᶜ
  have hG (p : ℕ × ℕ) : IsOpen (G p) :=
    ((hC p.1).isClosedMap_subtype_val _ (ho p.1 p.2).isClosed_compl).isOpen_compl
  have hEq : S = ⋂ p, G p := by
    ext x
    constructor
    · intro hx
      refine mem_iInter.mpr fun p => ?_
      rintro ⟨y, hy, hxy⟩
      have hyS : y ∈ ((↑) : C p.1 → X) ⁻¹' S := by simpa [hxy] using hx
      rw [he p.1] at hyS
      exact hy (mem_iInter.mp hyS p.2)
    · intro hx
      obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp cover x
      have hxS : (⟨x, hn⟩ : C n) ∈ ((↑) : C n → X) ⁻¹' S := by
        rw [he n]
        refine mem_iInter.mpr fun m => ?_
        by_contra hnm
        exact (mem_iInter.mp hx (n, m)) ⟨⟨x, hn⟩, hnm, rfl⟩
      exact hxS
  rw [hEq]
  exact IsGδ.iInter_of_isOpen hG
#print axioms BridgeReuseBatch02.countable_trace_layer_replay
#print axioms BridgeReuseBatch02.countable_live_compact_traces
#print axioms BridgeReuseBatch02.isGDelta_of_countably_closed_local_pieces
end BridgeReuseBatch02
