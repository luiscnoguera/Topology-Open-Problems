import Slice
open Set Topology
namespace P21Lift
universe u v
variable {X : Type u} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
  {I : Type v}

def sheets (U V : I → Set X) := {z : X × X | z.1 ≠ z.2 ∧ ∃ i, z.1 ∈ U i ∧ z.2 ∈ V i}

theorem projection (U V : I → Set X) (ho : ∀ i, IsOpen (U i)) :
    IsOpenMap (fun z : sheets U V => z.val.1) := by
  intro W hw
  obtain ⟨O,hO,hW⟩ := isOpen_induced_iff.mp hw
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨⟨⟨x,y⟩,ne,i,hx,hy⟩,h,rfl⟩
  let f := fun a : X => (a,y)
  have hxy : (x,y) ∈ O := by
    rw [← hW] at h
    exact h
  refine ⟨(U i ∩ {y}ᶜ) ∩ f ⁻¹' O,?_,((ho i).inter isClosed_singleton.isOpen_compl).inter
    (hO.preimage (continuous_id.prodMk continuous_const)),⟨hx,ne⟩,hxy⟩
  rintro a ⟨⟨ha,hn⟩,haz⟩
  refine ⟨⟨(a,y),hn,i,ha,hy⟩,?_,rfl⟩
  rw [← hW]
  exact haz

theorem build (U V : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, {i | x ∈ U i}.Countable)
    (hv : ∀ i, ∀ x ∈ U i, IsLindelof (V i \ {x}))
    (hit : ∀ x y : X, x < y →
      (∃ i, x ∈ U i ∧ ∃ z ∈ V i, x < z ∧ z ≤ y) ∧
      (∃ i, y ∈ U i ∧ ∃ z ∈ V i, x ≤ z ∧ z < y))
    (para : ∀ S : Set (X × X), (∀ z ∈ S, z.1 ≠ z.2) → ParacompactSpace S) :
    Slice.PCB X := by
  have hne : ∀ z ∈ sheets U V, z.1 ≠ z.2 := fun _ h => h.1
  letI := para (sheets U V) hne
  apply Slice.testSpace _ hne (projection U V ho)
  · intro x
    have he : {y | (x,y) ∈ sheets U V} = ⋃ i ∈ {i | x ∈ U i}, V i \ {x} := by
      ext y
      constructor
      · rintro ⟨hn,i,hi,hy⟩
        exact mem_iUnion₂.mpr ⟨i,hi,hy,Ne.symm hn⟩
      · intro h
        obtain ⟨i,hi,hy,hn⟩ := mem_iUnion₂.mp h
        exact ⟨Ne.symm hn,i,hi,hy⟩
    rw [he]
    exact Set.Countable.isLindelof_biUnion (hc x) (fun i hi => hv i x hi)
  · intro x y h
    obtain ⟨i,hi,z,hz,a,b⟩ := (hit x y h).1
    exact ⟨z,⟨a.ne,i,hi,hz⟩,a,b⟩
  · intro y x h
    obtain ⟨i,hi,z,hz,a,b⟩ := (hit x y h).2
    exact ⟨z,⟨b.ne',i,hi,hz⟩,a,b⟩

#print axioms projection
#print axioms build
end P21Lift
