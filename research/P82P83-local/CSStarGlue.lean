import P82P83NetworkCompression

open Set Filter Topology
namespace CSStarGlue
universe u v
variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- Local relative cs-star witnesses lift to one global point-countable family.
All labels remain bound to the member of the open cover carrying them. -/
theorem point_countable_csStar_glue
    (V : I → Set X) (hcover : ⋃ i, V i = univ)
    (hpc : ∀ x, {i | x ∈ V i}.Countable)
    (P : I → Set (Set X))
    (hcarried : ∀ i A, A ∈ P i → A ⊆ V i)
    (hlocalpc : ∀ i x, {A ∈ P i | x ∈ A}.Countable)
    (hlocal : ∀ i (g : ℕ → X) x, x ∈ V i → Tendsto g atTop (𝓝 x) →
      ∀ U, IsOpen U → x ∈ U →
        ∃ A ∈ P i, x ∈ A ∧ A ⊆ U ∧ ∀ n, ∃ m ≥ n, g m ∈ A) :
    NetworkCompression.CSStar (⋃ i, P i) ∧ ∀ x, {A ∈ ⋃ i, P i | x ∈ A}.Countable := by
  constructor
  · intro g x hg U hU hx
    have hc : x ∈ ⋃ i, V i := by rw [hcover]; trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    obtain ⟨A,hA,hxA,hAU,hseq⟩ := hlocal i g x hi hg U hU hx
    exact ⟨A,mem_iUnion.mpr ⟨i,hA⟩,hxA,hAU,hseq⟩
  · intro x
    let T := {i | x ∈ V i}
    have ht : (⋃ i ∈ T, {A ∈ P i | x ∈ A}).Countable :=
      (hpc x).biUnion (fun i _ => hlocalpc i x)
    refine Set.Countable.mono ?_ ht
    rintro A ⟨hA,hx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hcarried i A hi hx,hi,hx⟩⟩

#print axioms point_countable_csStar_glue
end CSStarGlue
