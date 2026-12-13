import Mathlib
open Set
namespace CantorEnds

theorem onePort {X : Type*} [TopologicalSpace X] {ι : Type*}
    (U : ι → Set X) (V : Set X) (hc : IsPreconnected V)
    (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hcover : V ⊆ ⋃ i, U i)
    (i j : ι) (hi : (V ∩ U i).Nonempty) (hj : (V ∩ U j).Nonempty) :
    i = j := by
  classical
  by_contra hne
  let W : Set X := ⋃ k : {k : ι // k ≠ i}, U k.val
  have hW : IsOpen W := isOpen_iUnion (fun k => ho k.val)
  have hVW : V ⊆ U i ∪ W := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hx)
    by_cases he : k = i
    · exact Or.inl (he ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,he⟩,hk⟩)
  have hjW : (V ∩ W).Nonempty := by
    obtain ⟨x,hx,hxj⟩ := hj
    exact ⟨x,hx,mem_iUnion.mpr ⟨⟨j,Ne.symm hne⟩,hxj⟩⟩
  obtain ⟨x,hx,hxi,hxW⟩ := hc (U i) W (ho i) hW hVW hi hjW
  obtain ⟨k,hk⟩ := mem_iUnion.mp hxW
  exact Set.disjoint_left.mp (hd i k.val (Ne.symm k.property)) hxi hk

theorem finitePortBound {X : Type*} [TopologicalSpace X]
    (n k : ℕ) (U : Fin n → Set X) (V : Fin k → Set X)
    (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hc : ∀ j, IsPreconnected (V j))
    (hcover : ∀ j, V j ⊆ ⋃ i, U i)
    (hmeet : ∀ i, ∃ j, (V j ∩ U i).Nonempty) :
    n ≤ k := by
  classical
  choose f hf using hmeet
  have hinj : Function.Injective f := by
    intro i j h
    apply onePort U (V (f i)) (hc (f i)) ho hd (hcover (f i)) i j (hf i)
    rw [h]
    exact hf j
  simpa using Fintype.card_le_of_injective f hinj

end CantorEnds
#print axioms CantorEnds.onePort
#print axioms CantorEnds.finitePortBound
