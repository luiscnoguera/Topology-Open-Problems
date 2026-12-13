import Mathlib
open Set MeasureTheory
namespace CantorTransport

def Rigid {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ g : X ≃ₜ X, g '' A = A → ∀ x ∈ A, g x = x

theorem rigid_image {X : Type*} [TopologicalSpace X] (A : Set X)
    (h : X ≃ₜ X) (hr : Rigid A) : Rigid (h '' A) := by
  intro g hg y hy
  obtain ⟨x,hx,rfl⟩ := hy
  let k : X ≃ₜ X := h.trans (g.trans h.symm)
  have hk : k '' A = A := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hgw : g (h w) ∈ h '' A := by
        rw [← hg]
        exact ⟨h w, ⟨w,hw,rfl⟩, rfl⟩
      obtain ⟨v,hv,he⟩ := hgw
      have hkv : k w = v := by
        simpa [k] using congrArg h.symm he.symm
      rw [hkv]
      exact hv
    · intro hz
      have hz' : h z ∈ g '' (h '' A) := by
        rw [hg]
        exact ⟨z,hz,rfl⟩
      obtain ⟨v,⟨w,hw,rfl⟩,he⟩ := hz'
      exact ⟨w,hw,by simpa [k] using congrArg h.symm he⟩
  have he := hr k hk x hx
  simpa [k] using congrArg h he

theorem transportedSubcarrier {X : Type*} [EMetricSpace X]
    (A T D : Set X) (h : X ≃ₜ X) (ht : T ⊆ A) (hd : h '' T = D)
    (d : ENNReal) (hD : dimH D = d) (hA : dimH (h '' A) ≤ d) :
    dimH (h '' A) = d := by
  have hsub : D ⊆ h '' A := by
    rw [← hd]
    exact Set.image_mono ht
  apply le_antisymm hA
  rw [← hD]
  exact dimH_mono hsub

theorem commonDimensionDifferentInvariant {X V : Type*} [EMetricSpace X]
    (inv : Set X → V) (A B : Set X) (ha : inv A ≠ inv B)
    (h k : X ≃ₜ X) (hh : inv (h '' A) = inv A)
    (hk : inv (k '' B) = inv B)
    (d : ENNReal) (hd1 : dimH (h '' A) = d) (hd2 : dimH (k '' B) = d) :
    dimH (h '' A) = dimH (k '' B) ∧ inv (h '' A) ≠ inv (k '' B) := by
  exact ⟨hd1.trans hd2.symm,by simpa [hh,hk] using ha⟩
end CantorTransport
#print axioms CantorTransport.rigid_image
#print axioms CantorTransport.transportedSubcarrier
#print axioms CantorTransport.commonDimensionDifferentInvariant

namespace CantorTransport

theorem patchDimensionBound {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    (f : X → Y) (P : ℕ → Set X) (d : ENNReal)
    (hL : ∀ n, ∃ K : NNReal, LipschitzOnWith K f (P n))
    (hP : ∀ n, dimH (P n) ≤ d) :
    dimH (f '' (⋃ n, P n)) ≤ d := by
  rw [Set.image_iUnion, dimH_iUnion]
  apply iSup_le
  intro n
  obtain ⟨K,hK⟩ := hL n
  exact hK.dimH_image_le.trans (hP n)

theorem spectrumGlue {X : Type*} [EMetricSpace X] (A T : Set X)
    (h : X ≃ₜ X) (s d : ENNReal) (hT : T ⊆ A)
    (hD : dimH (h '' T) = s)
    (hrest : dimH (h '' (A \ T)) ≤ d) (hds : d ≤ s) :
    dimH (h '' A) = s := by
  have hsplit : A = T ∪ (A \ T) := by
    ext x
    constructor
    · intro hx
      by_cases ht : x ∈ T
      · exact Or.inl ht
      · exact Or.inr ⟨hx,ht⟩
    · rintro (ht | ht)
      · exact hT ht
      · exact ht.1
  conv_lhs => rw [hsplit, Set.image_union, dimH_union, hD]
  exact max_eq_left (hrest.trans hds)

end CantorTransport

#print axioms CantorTransport.patchDimensionBound
#print axioms CantorTransport.spectrumGlue
