import P91P92WeakBases
open Set Filter Topology WeakBaseTransfer
universe u
namespace CompactWeakBaseRecovery
variable {X : Type u} [TopologicalSpace X]
/-- Closed subspaces inherit the countable weak-base test, with no assertion for arbitrary subspaces. -/
def closedRestriction (B : CountableWeakBase X) (F : Set X) (hF : IsClosed F) :
    CountableWeakBase F where
  sets x n := Subtype.val ⁻¹' B.sets x.val n
  center x n := B.center x.val n
  mono x := fun _ _ h => preimage_mono (B.mono x.val h)
  open_iff := by
    intro U
    constructor
    · intro hU x hx
      obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨n,hn⟩ := (B.open_iff V).mp hV x.val hx
      exact ⟨n,preimage_mono hn⟩
    · intro h
      let V : Set X := Subtype.val '' U ∪ Fᶜ
      have hv : IsOpen V := by
        apply (B.open_iff V).mpr
        intro x hx
        rcases hx with ⟨z,hz,rfl⟩|hx
        · obtain ⟨n,hn⟩ := h z hz
          refine ⟨n,?_⟩
          intro w hw
          by_cases hf : w ∈ F
          · exact Or.inl ⟨⟨w,hf⟩,hn hw,rfl⟩
          · exact Or.inr hf
        · obtain ⟨n,hn⟩ := (B.open_iff Fᶜ).mp hF.isOpen_compl x hx
          exact ⟨n,fun w hw => Or.inr (hn hw)⟩
      have he : Subtype.val ⁻¹' V = U := by
        ext x
        constructor
        · rintro (⟨z,hz,hzx⟩|hx)
          · exact (Subtype.ext hzx) ▸ hz
          · exact False.elim (hx x.property)
        · intro hx
          exact Or.inl ⟨x,hx,rfl⟩
      rw [← he]
      exact continuous_subtype_val.isOpen_preimage _ hv
#print axioms closedRestriction
end CompactWeakBaseRecovery
