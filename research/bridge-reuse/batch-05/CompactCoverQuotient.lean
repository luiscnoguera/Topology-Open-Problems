import Mathlib

open Set Filter Topology

theorem compactCover_quotient_of_sequential
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [SequentialSpace Y] {f : X → Y}
    (hf : Continuous f) (hs : Function.Surjective f)
    (hcover : ∀ K : Set Y, IsCompact K → ∃ L : Set X, IsCompact L ∧ f '' L = K) :
    IsQuotientMap f := by
  refine isQuotientMap_iff_isClosed.2 ⟨hs, fun A => ⟨fun hc => hc.preimage hf, ?_⟩⟩
  intro hc
  apply SequentialSpace.isClosed_of_seq
  intro u p hu ht
  let K : Set Y := insert p (range u)
  have hK : IsCompact K := by
    exact ht.isCompact_insert_range
  obtain ⟨L, hL, hlift⟩ := hcover K hK
  have hclosed : IsClosed (f '' (L ∩ f ⁻¹' A)) :=
    (IsCompact.image (hL.inter_right hc) hf).isClosed
  have htail : ∀ᶠ n in atTop, u n ∈ f '' (L ∩ f ⁻¹' A) := by
    exact Filter.Eventually.of_forall fun n => by
      have hn : u n ∈ f '' L := by
        rw [hlift]
        exact mem_insert_of_mem _ (mem_range_self n)
      obtain ⟨x, hx, he⟩ := hn
      refine ⟨x, ⟨hx, ?_⟩, he⟩
      change f x ∈ A
      rw [he]
      exact hu n
  have hp : p ∈ f '' (L ∩ f ⁻¹' A) := hclosed.mem_of_tendsto ht htail
  obtain ⟨x, hxp, rfl⟩ := hp
  exact hxp.2

#print axioms compactCover_quotient_of_sequential
