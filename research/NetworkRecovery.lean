import Mathlib
open Set
namespace NetworkRecovery
variable {X I : Type*} [TopologicalSpace X]
def CompactFinite (A : I → Set X) : Prop :=
  ∀ K : Set X, IsCompact K → {i | (K ∩ A i).Nonempty}.Finite
def KClosedTest (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, (∀ K : Set X, IsCompact K → ∃ C : Set X, IsClosed C ∧ S ∩ K = C ∩ K) → IsClosed S
theorem compact_finite_hcp (A : I → Set X) (hc : ∀ i, IsClosed (A i))
    (hf : CompactFinite A) (hk : KClosedTest X)
    (B : I → Set X) (hb : ∀ i, B i ⊆ A i) :
    IsClosed (⋃ i, closure (B i)) := by
  classical
  apply hk
  intro K hK
  let T := {i | (K ∩ A i).Nonempty}
  have ht : T.Finite := hf K hK
  let C := ⋃ i ∈ T, closure (B i)
  have hC : IsClosed C := ht.isClosed_biUnion (fun i _ => isClosed_closure)
  refine ⟨C,hC,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hKx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hAi : x ∈ A i := closure_minimal (hb i) (hc i) hi
    exact ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨x,hKx,hAi⟩,hi⟩⟩,hKx⟩
  · rintro ⟨hx,hKx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨_,hxB⟩ := mem_iUnion.mp hi
    exact ⟨mem_iUnion.mpr ⟨i,hxB⟩,hKx⟩
theorem hcp_closure_preserving (A : I → Set X)
    (h : ∀ B : I → Set X, (∀ i, B i ⊆ A i) → IsClosed (⋃ i, closure (B i)))
    (T : Set I) : closure (⋃ i ∈ T, A i) = ⋃ i ∈ T, closure (A i) := by
  classical
  let B : I → Set X := fun i => if i ∈ T then A i else ∅
  have hb : ∀ i, B i ⊆ A i := by intro i; by_cases hi : i ∈ T <;> simp [B,hi]
  have he : (⋃ i, closure (B i)) = ⋃ i ∈ T, closure (A i) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      by_cases ht : i ∈ T
      · exact ⟨i,ht,by simpa [B,ht] using hi⟩
      · simp [B,ht] at hi
    · rintro ⟨i,ht,hi⟩
      exact ⟨i,by simpa [B,ht] using hi⟩
  have hc : IsClosed (⋃ i ∈ T, closure (A i)) := he ▸ h B hb
  apply le_antisymm
  · apply closure_minimal _ hc
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨ht,hxA⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨ht,subset_closure hxA⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨ht,hxA⟩ := mem_iUnion.mp hi
    exact closure_mono (fun y hy => mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨ht,hy⟩⟩) hxA
#print axioms compact_finite_hcp
#print axioms hcp_closure_preserving
end NetworkRecovery
