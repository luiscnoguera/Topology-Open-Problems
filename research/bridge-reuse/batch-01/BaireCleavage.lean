import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Basic

open Set

namespace BridgeReuse

theorem uncountable_range_of_dense_split {X Z : Type*}
    [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [TopologicalSpace Z] [T1Space Z] (A : Set X)
    (hA : Dense A) (hAc : Dense Aᶜ) {f : X → Z} (hf : Continuous f)
    (hs : ∀ x ∈ A, ∀ y ∉ A, f x ≠ f y) : ¬ (range f).Countable := by
  intro hc
  letI : Countable (range f) := hc.to_subtype
  let F : range f → Set X := fun z => f ⁻¹' {z.1}
  have hclosed (z : range f) : IsClosed (F z) := isClosed_singleton.preimage hf
  have hcover : ⋃ z, F z = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.2 ⟨⟨f x, mem_range_self x⟩, rfl⟩
  obtain ⟨z, hz⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨x, hxI, hxA⟩ := hA.inter_open_nonempty _ isOpen_interior hz
  obtain ⟨y, hyI, hyA⟩ := hAc.inter_open_nonempty _ isOpen_interior hz
  have hx : f x = z.1 := (interior_subset (s := F z) hxI)
  have hy : f y = z.1 := (interior_subset (s := F z) hyI)
  exact hs x hxA y hyA (hx.trans hy.symm)

end BridgeReuse

#print axioms BridgeReuse.uncountable_range_of_dense_split
