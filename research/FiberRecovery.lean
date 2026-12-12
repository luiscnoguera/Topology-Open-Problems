import Mathlib
open Set
namespace FiberRecovery
variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
def HereditaryClosed {T : Type*} [TopologicalSpace T] (E : Set T) : Prop :=
  ∀ B : Set T, B ⊆ E → IsClosed B
def Fiber (E : Set (X × K)) (x : X) : Set K := {k | (x,k) ∈ E}
theorem compact_hereditary_closed_finite {T : Type*} [TopologicalSpace T]
    (E : Set T) (hc : IsCompact E) (hh : HereditaryClosed E) : E.Finite := by
  classical
  let U : E → Set T := fun x => (E \ {x.val})ᶜ
  have ho : ∀ i, IsOpen (U i) := fun i => (hh _ diff_subset).isOpen_compl
  have hcov : E ⊆ ⋃ i, U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,by simp [U]⟩
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover U ho hcov
  apply (F.finite_toSet.image (fun i : E => i.val)).subset
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨hiF,hiU⟩ := mem_iUnion.mp hi
  have he : x = i.val := by
    by_contra hn
    exact hiU ⟨hx,hn⟩
  exact ⟨i,hiF,he.symm⟩
theorem fiber_decomposition_forward [CompactSpace K] (E : Set (X × K))
    (h : HereditaryClosed E) :
    HereditaryClosed (Prod.fst '' E) ∧ ∀ x, (Fiber E x).Finite := by
  constructor
  · intro B hB
    have he : Prod.fst '' (E ∩ Prod.fst ⁻¹' B) = B := by
      ext x
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact hp.2
      · intro hx
        obtain ⟨p,hp,rfl⟩ := hB hx
        exact ⟨p,⟨hp,hx⟩,rfl⟩
    rw [← he]
    exact isClosedMap_fst_of_compactSpace _ (h _ inter_subset_left)
  · intro x
    have hh : HereditaryClosed (Fiber E x) := by
      intro B hB
      let j : K → X × K := fun k => (x,k)
      have he : j ⁻¹' (j '' B) = B := by
        ext k
        simp [j]
      have hc : Continuous j := continuous_const.prod_mk continuous_id
      rw [← he]
      exact (h _ (by rintro p ⟨k,hk,rfl⟩; exact hB hk)).preimage hc
    exact compact_hereditary_closed_finite _ (hh _ subset_rfl).isCompact hh
theorem fiber_decomposition_reverse [T1Space K] (E : Set (X × K))
    (hp : HereditaryClosed (Prod.fst '' E)) (hf : ∀ x, (Fiber E x).Finite) :
    HereditaryClosed E := by
  intro B hB
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro p hpB
  let U : Set X := (Prod.fst '' E \ {p.1})ᶜ
  let V : Set K := (Fiber B p.1)ᶜ
  have hoU : IsOpen U := (hp _ diff_subset).isOpen_compl
  have hfin : (Fiber B p.1).Finite := (hf _).subset (by intro k hk; exact hB hk)
  have hoV : IsOpen V := hfin.isClosed.isOpen_compl
  have hm : p ∈ U ×ˢ V := ⟨by simp [U],hpB⟩
  refine Filter.mem_of_superset ((hoU.prod hoV).mem_nhds hm) ?_
  intro q hq hqB
  have hqE : q.1 ∈ Prod.fst '' E := ⟨q,hB hqB,rfl⟩
  have he : q.1 = p.1 := by
    by_contra hn
    exact hq.1 ⟨hqE,hn⟩
  apply hq.2
  change (p.1,q.2) ∈ B
  rw [← he]
  exact hqB
theorem fiber_decomposition [CompactSpace K] [T1Space K] (E : Set (X × K)) :
    HereditaryClosed E ↔ HereditaryClosed (Prod.fst '' E) ∧ ∀ x, (Fiber E x).Finite :=
  ⟨fiber_decomposition_forward E,fun h => fiber_decomposition_reverse E h.1 h.2⟩
#print axioms compact_hereditary_closed_finite
#print axioms fiber_decomposition
end FiberRecovery
