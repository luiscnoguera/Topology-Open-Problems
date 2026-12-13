import Mathlib

open Set Filter Topology Function

namespace P84RelativeClopenCodes

/-- The compact-inverse condition in the question is properness, even when
the metric target is not locally compact. -/
theorem proper_of_compact_inverse {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    {p : X → Z} (hc : Continuous p)
    (hK : ∀ K : Set Z, IsCompact K → IsCompact (p ⁻¹' K)) :
    IsProperMap p := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hc, ?_, fun z => hK {z} isCompact_singleton⟩
  intro A hA
  apply IsSeqClosed.isClosed
  intro u z hu hlim
  choose v hv he using hu
  have hvK : ∀ n, v n ∈ p ⁻¹' (insert z (range u)) := by
    intro n
    change p (v n) ∈ insert z (range u)
    rw [he n]
    exact mem_insert_of_mem _ ⟨n, rfl⟩
  obtain ⟨x, _, φ, hφ, hvlim⟩ :=
    (hK _ hlim.isCompact_insert_range).isSeqCompact hvK
  have h1 : Tendsto (p ∘ (v ∘ φ)) atTop (𝓝 (p x)) :=
    (hc.tendsto x).comp hvlim
  have h2 : Tendsto (p ∘ (v ∘ φ)) atTop (𝓝 z) := by
    rw [show p ∘ (v ∘ φ) = u ∘ φ from funext fun n => he (φ n)]
    exact hlim.comp hφ.tendsto_atTop
  exact ⟨x, hA.mem_of_tendsto hvlim (Eventually.of_forall fun n => hv (φ n)),
    tendsto_nhds_unique h1 h2⟩

/-- A nonempty countable space with no nonempty compact open subset cannot
have a proper code into any complete metric space. -/
theorem no_proper_complete_code {X Z : Type*} [TopologicalSpace X]
    [Nonempty X] [Countable X] [MetricSpace Z] [CompleteSpace Z]
    (p : X → Z)
    (hNo : ∀ U : Set X, IsOpen U → IsCompact U → ¬ U.Nonempty) :
    ¬ IsProperMap p := by
  intro hp
  let R := range p
  have hR : IsClosed R := hp.isClosedMap.isClosed_range
  letI : CompleteSpace R := hR.completeSpace_coe
  letI : Countable R := (countable_range p).to_subtype
  letI : Nonempty R := ⟨⟨p (Classical.choice ‹Nonempty X›), ⟨_, rfl⟩⟩⟩
  have hcover : (⋃ i : R, ({i} : Set R)) = univ := by
    ext x
    simp
  obtain ⟨z, w, hw⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun i : R => (isClosed_singleton : IsClosed ({i} : Set R))) hcover
  have hwz : w ∈ ({z} : Set R) := interior_subset hw
  have hz : z ∈ interior ({z} : Set R) := by
    have he : w = z := Set.mem_singleton_iff.mp hwz
    simpa only [he] using hw
  have hEq : interior ({z} : Set R) = {z} :=
    Subset.antisymm interior_subset (singleton_subset_iff.mpr hz)
  have hOpen : IsOpen ({z} : Set R) := hEq ▸ isOpen_interior
  let q : X → R := fun x => ⟨p x, ⟨x, rfl⟩⟩
  have hq : Continuous q := hp.continuous.subtype_mk _
  have hpre : q ⁻¹' {z} = p ⁻¹' {z.val} := by
    ext x
    change q x = z ↔ p x = z.val
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hCompact : IsCompact (q ⁻¹' {z}) := by
    rw [hpre]
    exact hp.isCompact_preimage isCompact_singleton
  obtain ⟨x, hx⟩ := z.property
  exact hNo _ (hOpen.preimage hq) hCompact ⟨x, Subtype.ext hx⟩

/-- A tail of fixed coordinates, not merely finite branching at each
stage, gives a finite code range on a compact set. -/
theorem finite_code_image_of_constant_tail {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (p : X → ℕ → ℕ) (hp : Continuous p)
    (N : ℕ) (v : ℕ → ℕ)
    (htail : ∀ x ∈ K, ∀ n, N ≤ n → p x n = v n) :
    (p '' K).Finite := by
  let trunc : (ℕ → ℕ) → (Fin N → ℕ) := fun a i => a i.val
  have htrunc : Continuous trunc := continuous_pi fun i => continuous_apply i.val
  have hfin : (trunc '' (p '' K)).Finite :=
    ((hK.image hp).image htrunc).finite_of_discrete
  apply hfin.of_finite_image
  intro a ha b hb he
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  funext n
  by_cases hn : n < N
  · exact congrFun he ⟨n, hn⟩
  · exact (htail x hx n (Nat.le_of_not_gt hn)).trans
      (htail y hy n (Nat.le_of_not_gt hn)).symm

/-- The actual image of a tagged code, with its subspace topology. -/
def relativeCode {X A T : Type*} (p : X → A) (t : X → T) :
    X → range (fun x => (p x, t x)) :=
  fun x => ⟨(p x, t x), ⟨x, rfl⟩⟩

/-- The label tag makes an embedding of a fiber closed in the relative
code space, without asserting that its image is closed in Baire space. -/
theorem tagged_closed_embedding {X A T : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace T] [T1Space T]
    (p : X → A) (t : X → T) (hp : Continuous p) (ht : Continuous t)
    {F : Set X} {b : T} (hF : F = t ⁻¹' {b})
    (he : IsEmbedding (p ∘ (Subtype.val : F → X))) :
    IsClosedEmbedding (relativeCode p t ∘ (Subtype.val : F → X)) := by
  have hc : Continuous (relativeCode p t) :=
    (hp.prodMk ht).subtype_mk _
  let r : range (fun x => (p x, t x)) → A := fun z => z.val.1
  have hr : Continuous r := continuous_fst.comp continuous_subtype_val
  have he' : IsEmbedding (relativeCode p t ∘ (Subtype.val : F → X)) :=
    IsEmbedding.of_comp (hc.comp continuous_subtype_val) hr
      (show IsEmbedding (r ∘ (relativeCode p t ∘ (Subtype.val : F → X))) from he)
  refine ⟨he', ?_⟩
  have hrange :
      range (relativeCode p t ∘ (Subtype.val : F → X)) =
        {z | z.val.2 = b} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      change t x.val = b
      have hsub : F ⊆ t ⁻¹' {b} := by rw [hF]
      exact hsub x.property
    · intro hz
      obtain ⟨x, hx⟩ := z.property
      have hx2 : t x = b := (congrArg Prod.snd hx).trans hz
      have hxF : x ∈ F := by
        rw [hF]
        exact hx2
      exact ⟨⟨x, hxF⟩, Subtype.ext hx⟩
  rw [hrange]
  exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)

/-- An embedding need not be closed in its original target; the relative
tag ensures the exact compact-inverse property in the new target. -/
theorem tagged_compact_inverse {X A T : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace T] [T1Space T]
    (p : X → A) (t : X → T) (hp : Continuous p) (ht : Continuous t)
    {F : Set X} {b : T} (hF : F = t ⁻¹' {b})
    (he : IsEmbedding (p ∘ (Subtype.val : F → X)))
    {K : Set (range (fun x => (p x, t x)))} (hK : IsCompact K) :
    IsCompact ((relativeCode p t ∘ (Subtype.val : F → X)) ⁻¹' K) :=
  (tagged_closed_embedding p t hp ht hF he).isCompact_preimage hK

/-- A common countable pool on a dense G-delta cannot have every code
cell nowhere dense in a Baire space. -/
theorem global_pool_obstruction {X Z : Type*} [TopologicalSpace X]
    [BaireSpace X] [Nonempty X] [TopologicalSpace Z] [T1Space Z]
    (p : X → Z) (hp : Continuous p) {D : Set Z} (hD : D.Countable)
    {S : Set X} (hS : IsGδ S) (hd : Dense S) (hcover : S ⊆ p ⁻¹' D)
    (hNo : ∀ z ∈ D, interior (p ⁻¹' {z}) = ∅) : False := by
  have hsub : S ⊆ ⋃ z ∈ D, p ⁻¹' {z} := by
    intro x hx
    exact mem_iUnion.mpr ⟨p x, mem_iUnion.mpr ⟨hcover hx, rfl⟩⟩
  have hDense := hS.dense_biUnion_interior_of_closed hd hD
    (fun z _ => isClosed_singleton.preimage hp) hsub
  obtain ⟨x, hx⟩ := hDense.nonempty
  obtain ⟨z, hz⟩ := mem_iUnion.mp hx
  obtain ⟨hzD, hzx⟩ := mem_iUnion.mp hz
  rw [hNo z hzD] at hzx
  exact hzx

#print axioms proper_of_compact_inverse
#print axioms no_proper_complete_code
#print axioms finite_code_image_of_constant_tail
#print axioms tagged_closed_embedding
#print axioms tagged_compact_inverse
#print axioms global_pool_obstruction

end P84RelativeClopenCodes
