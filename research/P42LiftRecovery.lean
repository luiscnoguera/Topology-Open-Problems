import Mathlib

namespace P42LiftRecovery
open Set Filter Topology
universe u v w
variable {X : Type u} {Y : Type v} {I : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed discrete family, expressed without subtype bookkeeping. -/
def ClosedDiscrete (S : Set X) : Prop :=
  ∀ A ⊆ S, IsClosed A

theorem closedDiscrete_image {S : Set X} {f : X → Y}
    (hf : IsClosedMap f) (hs : ClosedDiscrete S) : ClosedDiscrete (f '' S) := by
  intro A ha
  have hEq : f '' (S ∩ f ⁻¹' A) = A := by
    ext y
    constructor
    · rintro ⟨x,⟨_,hx⟩,rfl⟩
      exact hx
    · intro hy
      obtain ⟨x,hx,rfl⟩ := ha hy
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  rw [← hEq]
  exact hf _ (hs _ inter_subset_left)

theorem closedDiscrete_preimage_subtype {S T : Set X} (h : ClosedDiscrete S) :
    ClosedDiscrete (Subtype.val ⁻¹' S : Set T) := by
  intro A ha
  have hi : (Subtype.val '' A) ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ha hx
  have hclosed := (h (Subtype.val '' A) hi).preimage (continuous_subtype_val : Continuous (Subtype.val : T → X))
  rwa [preimage_image_eq _ Subtype.val_injective] at hclosed

theorem countable_closedDiscrete_of_map {f : X → Y} {S : Set X} {D : Set Y}
    (hf : IsClosedMap f) (hS : ClosedDiscrete S) (hSD : f '' S ⊆ D)
    (hD : ∀ A ⊆ D, ClosedDiscrete A → A.Countable)
    (hF : ∀ y : Y, ∀ A : Set (f ⁻¹' {y}), ClosedDiscrete A → A.Countable) :
    S.Countable := by
  have hi := hD (f '' S) hSD (closedDiscrete_image hf hS)
  have hh (y : Y) : (S ∩ f ⁻¹' {y}).Countable := by
    let A : Set (f ⁻¹' {y}) := Subtype.val ⁻¹' S
    have ha : A.Countable := hF y A (closedDiscrete_preimage_subtype hS)
    have heq : (Subtype.val '' A : Set X) = S ∩ f ⁻¹' {y} := by
      ext x
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact ⟨hb,b.property⟩
      · rintro ⟨hx,hxy⟩
        exact ⟨⟨x,hxy⟩,hx,rfl⟩
    exact heq ▸ ha.image Subtype.val
  apply (hi.biUnion (fun y _ => hh y)).mono
  intro x hx
  exact mem_iUnion.mpr ⟨f x,mem_iUnion.mpr ⟨mem_image_of_mem f hx,hx,mem_singleton _⟩⟩

/-- If a family on an open complement is cut away from a closed buffer,
it is locally finite even at the excluded core. This packages the
7/2 upper construction independently of the star estimates. -/
theorem buffer_cut_locallyFinite {C G : Set X} (hC : IsClosed C)
    (hG : IsOpen G) (hCG : C ⊆ G)
    {R : I → Set (Cᶜ : Set X)} (hlf : LocallyFinite R) :
    LocallyFinite (fun i => (Subtype.val '' R i : Set X) \ closure G) := by
  intro x
  by_cases hx : x ∈ C
  · refine ⟨G,hG.mem_nhds (hCG hx),finite_empty.subset ?_⟩
    rintro _ ⟨y,hy,hyG⟩
    exact (hy.2 (subset_closure hyG)).elim
  · obtain ⟨N,hN,hf⟩ := hlf ⟨x,hx⟩
    have ho : IsOpen (Cᶜ : Set X) := hC.isOpen_compl
    refine ⟨Subtype.val '' N,?_,hf.subset ?_⟩
    · change Subtype.val '' N ∈ 𝓝 ((⟨x,hx⟩ : (Cᶜ : Set X)) : X)
      rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq]
      exact Filter.mem_map.mpr (mem_of_superset hN (fun y hy => mem_image_of_mem _ hy))
    · rintro i ⟨y,hy,hyN⟩
      obtain ⟨a,ha,hay⟩ := hy.1
      obtain ⟨b,hb,hby⟩ := hyN
      have he : a = b := Subtype.ext (hay.trans hby.symm)
      exact ⟨a,ha,he ▸ hb⟩

-- Exact replays of the compact projection and the two clipping helpers.
theorem compact_projection_closed {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    IsClosedMap (Prod.fst : X × K → X) := isClosedMap_fst_of_compactSpace

theorem closed_buffer_intersection {G R : Set X} (hR : IsOpen R) :
    IsOpen (R ∩ (closure G)ᶜ) := IsOpen.sdiff hR isClosed_closure

theorem clipped_family {F : I → Set X} (hf : LocallyFinite F) (G : Set X) :
    LocallyFinite (fun i => F i ∩ (closure G)ᶜ) :=
  LocallyFinite.subset hf fun _ => inter_subset_left

#print axioms compact_projection_closed
#print axioms closed_buffer_intersection
#print axioms clipped_family
#print axioms closedDiscrete_image
#print axioms closedDiscrete_preimage_subtype
#print axioms countable_closedDiscrete_of_map
#print axioms buffer_cut_locallyFinite
end P42LiftRecovery
