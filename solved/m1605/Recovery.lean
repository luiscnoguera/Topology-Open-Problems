import Mathlib

namespace Madrid
set_option autoImplicit false

theorem finite_stage {I X : Type*} [Nonempty I] (W : I → X → Prop)
    (chain : ∀ i j, (∀ x, W i x → W j x) ∨ (∀ x, W j x → W i x))
    (s : Finset X) (h : ∀ x ∈ s, ∃ i, W i x) : ∃ i, ∀ x ∈ s, W i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨i, hi⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    simp only [Finset.forall_mem_insert]
    rcases chain i j with hij | hji
    · exact ⟨j, hij a hi, hj⟩
    · exact ⟨i, hi, fun x hx => hji x (hj x hx)⟩

theorem kernel_transfer {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (K : AddSubgroup G) (U : Set G)
    (ho : IsOpen U) (hz : (0 : G) ∈ U) (hs : U ⊆ K) :
    IsOpen (K : Set G) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h : Continuous (fun y : G => y - x) := continuous_id.sub continuous_const
  apply Filter.mem_of_superset ((ho.preimage h).mem_nhds (x := x) (by simpa using hz))
  intro y hy
  change y - x ∈ U at hy
  simpa only [sub_add_cancel] using K.add_mem (hs hy) hx

#print axioms finite_stage
#print axioms kernel_transfer
end Madrid
