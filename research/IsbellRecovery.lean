import Mathlib
open Set
namespace IsbellRecovery
variable {X Z : Type*} [TopologicalSpace X]
structure ScottFamily (A : Set (Set X)) : Prop where
  opens : ∀ U ∈ A, IsOpen U
  upward : ∀ U ∈ A, ∀ V, IsOpen V → U ⊆ V → V ∈ A
  directed : ∀ D : Set (Set X), D.Nonempty → DirectedOn (· ⊆ ·) D →
    (∀ U ∈ D, IsOpen U) → ⋃₀ D ∈ A → ∃ U ∈ D, U ∈ A
def Restrict (A : Set (Set X)) (H : Set X) : Set (Set X) :=
  {U | IsOpen U ∧ U ∪ Hᶜ ∈ A}
theorem closed_restriction (A : Set (Set X)) (H : Set X)
    (hA : ScottFamily A) (hH : IsClosed H) : ScottFamily (Restrict A H) := by
  refine ⟨fun U hU => hU.1,?_,?_⟩
  · intro U hU V hV hUV
    exact ⟨hV,hA.upward _ hU.2 _ (hV.union hH.isOpen_compl) (union_subset_union_left _ hUV)⟩
  · intro D hD hd ho hmem
    let E := (fun U : Set X => U ∪ Hᶜ) '' D
    have he : E.Nonempty := hD.image _
    have hed : DirectedOn (· ⊆ ·) E := by
      rintro _ ⟨U,hU,rfl⟩ _ ⟨V,hV,rfl⟩
      obtain ⟨W,hW,hUW,hVW⟩ := hd U hU V hV
      exact ⟨W ∪ Hᶜ,⟨W,hW,rfl⟩,union_subset_union_left _ hUW,union_subset_union_left _ hVW⟩
    have heo : ∀ U ∈ E, IsOpen U := by
      rintro _ ⟨U,hU,rfl⟩
      exact (ho U hU).union hH.isOpen_compl
    have hs : ⋃₀ E = ⋃₀ D ∪ Hᶜ := by
      ext x
      constructor
      · intro hx
        obtain ⟨_,⟨U,hU,rfl⟩,hx⟩ := mem_sUnion.mp hx
        exact hx.elim (fun h => Or.inl (mem_sUnion.mpr ⟨U,hU,h⟩)) Or.inr
      · intro hx
        rcases hx with hx|hx
        · obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hx
          exact mem_sUnion.mpr ⟨_,⟨U,hU,rfl⟩,Or.inl hxU⟩
        · obtain ⟨U,hU⟩ := hD
          exact mem_sUnion.mpr ⟨_,⟨U,hU,rfl⟩,Or.inr hx⟩
    obtain ⟨_,⟨U,hU,rfl⟩,hUA⟩ := hA.directed E he hed heo (hs.symm ▸ hmem.2)
    exact ⟨U,hU,ho U hU,hUA⟩
def Test (A : Set (Set X)) (V : Set Z) : Set (X → Z) := {f | f ⁻¹' V ∈ A}
omit [TopologicalSpace X] in
theorem separated_tests (A B : Set (Set X)) (H : Set X) (V W : Set Z)
    (hpair : ∀ U ∈ B, ∀ T ∈ B, U ∩ T ∈ A)
    (hhit : ∀ U ∈ A, (U ∩ H).Nonempty)
    (hv : Disjoint V W) : Disjoint (Test B V) (Test (Restrict B H) W) := by
  apply disjoint_left.mpr
  intro f hf hg
  obtain ⟨x,hx,hH⟩ := hhit _ (hpair _ hf _ hg.2)
  rcases hx.2 with hw|hn
  · exact disjoint_left.mp hv hx.1 hw
  · exact hn hH
theorem outside_test_hits (A : Set (Set X)) (hA : ScottFamily A)
    (g : X → Z) (O : Set Z) (ho : IsOpen (g ⁻¹' O))
    (hg : g ∉ Test A O) : ∀ U ∈ A, (U ∩ (g ⁻¹' O)ᶜ).Nonempty := by
  intro U hU
  by_contra hn
  apply hg
  apply hA.upward U hU _ ho
  intro x hx
  by_contra h
  exact hn ⟨x,hx,h⟩
#print axioms closed_restriction
#print axioms separated_tests
#print axioms outside_test_hits
end IsbellRecovery
