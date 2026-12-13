import Components
import PerfectRecovery

open Set Topology TopologicalSpace FunctionCertificates P76Components P76PerfectRecovery

namespace P76LocalRecovery
set_option autoImplicit false
set_option warningAsError true

-- Candidate source only: compilation and axiom audit have not run.
variable {X B Z : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Z]

def ScottLift (q : X → B) : Prop :=
  ∀ H : Set (Set B), CompactFamily H → ∀ V ∈ H,
    ∃ L : Set (Set X), CompactFamily L ∧ q ⁻¹' V ∈ L ∧
      ∀ W : Set B, IsOpen W → q ⁻¹' W ∈ L → W ∈ H

def allLifts (q : X → B) (H : Set (Set B)) : Set (Set X) :=
  {U | ∃ L : Set (Set X), CompactFamily L ∧
    (∀ W : Set B, IsOpen W → q ⁻¹' W ∈ L → W ∈ H) ∧ U ∈ L}

theorem allLifts_compact (q : X → B) (H : Set (Set B)) :
    CompactFamily (allLifts q H) := by
  refine ⟨?_,?_,?_⟩
  · rintro U ⟨L,hL,_,hU⟩
    exact hL.1 U hU
  · rintro U ⟨L,hL,ht,hU⟩ V hV hUV
    exact ⟨L,hL,ht,hL.2.1 U hU V hV hUV⟩
  · rintro C hC ⟨L,hL,ht,hU⟩
    obtain ⟨F,hF,hFL⟩ := hL.2.2 C hC hU
    exact ⟨F,hF,L,hL,ht,hFL⟩

theorem allLifts_exact (q : X → B) (hs : ScottLift q)
    (H : Set (Set B)) (hH : CompactFamily H) (U : Set B) (hU : IsOpen U) :
    q ⁻¹' U ∈ allLifts q H ↔ U ∈ H := by
  constructor
  · rintro ⟨L,_,ht,hpre⟩
    exact ht U hU hpre
  · intro hu
    obtain ⟨L,hL,hpre,ht⟩ := hs H hH U hu
    exact ⟨L,hL,ht,hpre⟩

theorem scott_descend (q : X → B) (hq : Continuous q) (hl : ScottLift q)
    (hX : coTopology X Z = isTopology X Z) :
    coTopology B Z = isTopology B Z := by
  apply compresses_iff_topologies.mp
  -- Local lifts are united into one exact lift before calling the old transport.
  have hcompress : Compresses X Z := compresses_iff_topologies.mpr hX
  intro H hH W hW f hf hmem
  let L := allLifts q H
  have hL : CompactFamily L := allLifts_compact q H
  have hpre : (f ∘ q) ⁻¹' W ∈ L :=
    (allLifts_exact q hl H hH _ (hW.preimage hf)).mpr hmem
  obtain ⟨F,hF,hall⟩ := hcompress L hL W hW (f ∘ q) (hf.comp hq) hpre
  classical
  let push : Set X × Set Z → Set B × Set Z := fun t => (q '' t.1,t.2)
  refine ⟨F.image push,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hc,ho,hm⟩ := hF v hv
    exact ⟨hc.image hq,ho,by rintro y ⟨x,hx,rfl⟩; exact hm hx⟩
  · intro g hg htest
    apply (allLifts_exact q hl H hH _ (hW.preimage hg)).mp
    exact hall (g ∘ q) (hg.comp hq) (fun t ht x hx =>
      htest (push t) (Finset.mem_image.mpr ⟨t,ht,rfl⟩) ⟨x,hx,rfl⟩)

theorem image_preimage_surj (q : X → B) (hs : Function.Surjective q) (V : Set B) :
    q '' (q ⁻¹' V) = V := by
  ext b
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hb
    obtain ⟨x,rfl⟩ := hs b
    exact ⟨x,hb,rfl⟩

theorem open_scottLift (q : X → B) (hq : Continuous q)
    (ho : IsOpenMap q) (hs : Function.Surjective q) : ScottLift q := by
  intro H hH V hV
  let L := transport (fun U : Set X => q '' U) H
  refine ⟨L,image_family q ho H hH,?_,?_⟩
  · refine ⟨(hH.1 V hV).preimage hq,?_⟩
    rwa [image_preimage_surj q hs]
  · intro W _ hW
    have h : q '' (q ⁻¹' W) ∈ H := hW.2
    rwa [image_preimage_surj q hs] at h

theorem open_descend (q : X → B) (hq : Continuous q)
    (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hX : coTopology X Z = isTopology X Z) :
    coTopology B Z = isTopology B Z := by
  -- This concrete case directly imports the previous exact-lift theorem.
  apply compresses_iff_topologies.mp
  apply compresses_descend q hq (compresses_iff_topologies.mpr hX)
    (transport (fun U : Set X => q '' U)) (image_family q ho)
  intro H U hU
  change (IsOpen (q ⁻¹' U) ∧ q '' (q ⁻¹' U) ∈ H) ↔ U ∈ H
  rw [image_preimage_surj q hs]
  exact and_iff_right (hU.preimage hq)

/-- Only the closed carrier is required to have closed images and compact fibres. -/
def ProperCut (q : X → B) (A : Set X) : Prop :=
  IsClosed A ∧ (∀ D : Set X, IsClosed D → D ⊆ A → IsClosed (q '' D)) ∧
    ∀ b : B, IsCompact (A ∩ q ⁻¹' ({b} : Set B))

def ProperCutCover (q : X → B) : Prop :=
  ∀ x : X, ∃ A : Set X, ProperCut q A ∧ x ∈ interior A

theorem properCut_empty (q : X → B) : ProperCut q ∅ := by
  refine ⟨isClosed_empty,?_,?_⟩
  · intro D _ hD
    have he : D = ∅ := subset_empty_iff.mp hD
    simp [he]
  · intro b
    simp

theorem properCut_union (q : X → B) {A D : Set X}
    (ha : ProperCut q A) (hd : ProperCut q D) : ProperCut q (A ∪ D) := by
  refine ⟨ha.1.union hd.1,?_,?_⟩
  · intro F hF hsub
    have he : F = (F ∩ A) ∪ (F ∩ D) := by
      ext x
      constructor
      · intro hx
        rcases hsub hx with h | h
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr ⟨hx,h⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    rw [he,image_union]
    exact (ha.2.1 _ (hF.inter ha.1) inter_subset_right).union
      (hd.2.1 _ (hF.inter hd.1) inter_subset_right)
  · intro b
    have he : (A ∪ D) ∩ q ⁻¹' ({b} : Set B) =
        (A ∩ q ⁻¹' ({b} : Set B)) ∪ (D ∩ q ⁻¹' ({b} : Set B)) := by
      ext x
      constructor
      · rintro ⟨h,hb⟩
        rcases h with h | h
        · exact Or.inl ⟨h,hb⟩
        · exact Or.inr ⟨h,hb⟩
      · rintro (h | h)
        · exact ⟨Or.inl h.1,h.2⟩
        · exact ⟨Or.inr h.1,h.2⟩
    rw [he]
    exact (ha.2.2 b).union (hd.2.2 b)

theorem properCut_finset (q : X → B) (F : Finset (Set X))
    (hF : ∀ A ∈ F, ProperCut q A) : ProperCut q (⋃₀ (↑F : Set (Set X))) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using properCut_empty q
  | @insert A F hAF ih =>
    rw [Finset.coe_insert,sUnion_insert]
    exact properCut_union q (hF A (Finset.mem_insert_self _ _))
      (ih (fun D hD => hF D (Finset.mem_insert_of_mem hD)))

theorem properCut_compact (q : X → B) {A : Set X} (ha : ProperCut q A)
    (L : Set B) (hL : IsCompact L) : IsCompact (A ∩ q ⁻¹' L) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro I U hU hcov
  have hex (b : L) : ∃ F : Finset I, A ∩ q ⁻¹' ({b.val} : Set B) ⊆ ⋃ i ∈ F, U i := by
    have hsub : A ∩ q ⁻¹' ({b.val} : Set B) ⊆ ⋃ i, U i := by
      intro x hx
      apply hcov
      exact ⟨hx.1,(mem_singleton_iff.mp hx.2).symm ▸ b.property⟩
    exact (ha.2.2 b.val).elim_finite_subcover U hU hsub
  choose F hF using hex
  let E : L → Set X := fun b => ⋃ i ∈ F b, U i
  let T : L → Set B := fun b => (q '' (A \ E b))ᶜ
  have hE (b : L) : IsOpen (E b) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
  have hT (b : L) : IsOpen (T b) :=
    (ha.2.1 _ (ha.1.inter (hE b).isClosed_compl) diff_subset).isOpen_compl
  have hbT (b : L) : b.val ∈ T b := by
    rintro ⟨x,hx,he⟩
    exact hx.2 (hF b ⟨hx.1,mem_singleton_iff.mpr he⟩)
  have hcover : L ⊆ ⋃ b : L, T b :=
    fun b hb => mem_iUnion.mpr ⟨⟨b,hb⟩,hbT ⟨b,hb⟩⟩
  obtain ⟨G,hG⟩ := hL.elim_finite_subcover T hT hcover
  refine ⟨G.biUnion F,?_⟩
  intro x hx
  obtain ⟨b,hbG,hb⟩ := mem_iUnion₂.mp (hG hx.2)
  have hxE : x ∈ E b := by
    by_contra hn
    exact hb ⟨x,⟨hx.1,hn⟩,rfl⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxE
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_biUnion.mpr ⟨b,hbG,hi⟩,hxi⟩

/-- Finite support first; regular shrinking second. The chosen carrier
may depend on the compact family and the original open. -/
theorem proper_shrink [RegularSpace X] (q : X → B) (hp : ProperCutCover q)
    (H : Set (Set X)) (hH : CompactFamily H) (U : Set X) (hU : U ∈ H) :
    ∃ V ∈ H, ∃ A : Set X, ProperCut q A ∧ closure V ⊆ U ∧ closure V ⊆ A := by
  classical
  let C : Set (Set X) := {O | ∃ A : Set X, ProperCut q A ∧ O = interior A}
  have hC : ∀ O ∈ C, IsOpen O := by
    rintro O ⟨A,_,rfl⟩
    exact isOpen_interior
  have hcover : ⋃₀ C = (univ : Set X) := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨A,hA,hx⟩ := hp x
    exact mem_sUnion.mpr ⟨interior A,⟨A,hA,rfl⟩,hx⟩
  obtain ⟨F,hFC,hUF⟩ := finite_support C hC hcover H hH U hU
  have hrep (O : F) : ∃ A : Set X, ProperCut q A ∧ O.val = interior A :=
    hFC O.val O.property
  choose A hA he using hrep
  let G : Finset (Set X) := F.attach.image A
  let D : Set X := ⋃₀ (↑G : Set (Set X))
  have hD : ProperCut q D := by
    apply properCut_finset q
    intro R hR
    obtain ⟨O,_,rfl⟩ := Finset.mem_image.mp hR
    exact hA O
  have hFD : ⋃₀ (↑F : Set (Set X)) ⊆ D := by
    intro x hx
    obtain ⟨O,hOF,hxO⟩ := mem_sUnion.mp hx
    let o : F := ⟨O,hOF⟩
    have hxi : x ∈ interior (A o) := by
      rw [← he o]
      exact hxO
    exact mem_sUnion.mpr ⟨A o,Finset.mem_image.mpr ⟨o,Finset.mem_attach _ _,rfl⟩,
      interior_subset hxi⟩
  obtain ⟨V,hVH,hcl⟩ := shrink_family H hH _ hUF
  exact ⟨V,hVH,D,hD,hcl.trans inter_subset_left,hcl.trans (inter_subset_right.trans hFD)⟩

theorem consonant_cut_ascent [RegularSpace X] (q : X → B)
    (hq : Continuous q) (hp : ProperCutCover q) (hB : Consonant B) :
    Consonant X := by
  classical
  intro H hH U hU
  obtain ⟨V,hVH,A,hA,hclU,hclA⟩ := proper_shrink q hp H hH U hU
  have hVo := hH.1 V hVH
  let T : Set B → Set X := fun O => V ∩ q ⁻¹' O
  have hT : ∀ C : Set (Set B), T (⋃₀ C) = ⋃₀ (T '' C) := by
    intro C
    ext x
    constructor
    · intro hx
      obtain ⟨O,hO,hxO⟩ := mem_sUnion.mp hx.2
      exact mem_sUnion.mpr ⟨T O,⟨O,hO,rfl⟩,hx.1,hxO⟩
    · rintro ⟨O,⟨P,hP,rfl⟩,hx⟩
      exact ⟨hx.1,mem_sUnion.mpr ⟨P,hP,hx.2⟩⟩
  let M := transport T H
  have hM : CompactFamily M := transport_compact T
    (fun O hO => hVo.inter (hO.preimage hq))
    (fun _ _ h x hx => ⟨hx.1,h hx.2⟩) hT H hH
  have htop : (univ : Set B) ∈ M := by
    refine ⟨isOpen_univ,?_⟩
    simpa [T] using hVH
  obtain ⟨L,hL,_,hgen⟩ := hB M hM univ htop
  let K : Set X := (A ∩ q ⁻¹' L) ∩ closure V
  have hK : IsCompact K := (properCut_compact q hA L hL).inter_right isClosed_closure
  refine ⟨K,hK,fun x hx => hclU hx.2,?_⟩
  intro O hO hKO
  let R : Set B := (q '' (closure V \ O))ᶜ
  have hR : IsOpen R := (hA.2.1 _
    (isClosed_closure.inter hO.isClosed_compl) (fun x hx => hclA hx.1)).isOpen_compl
  have hLR : L ⊆ R := by
    intro b hb hbad
    obtain ⟨x,hx,rfl⟩ := hbad
    exact hx.2 (hKO ⟨⟨hclA hx.1,hb⟩,hx.1⟩)
  have hm := (hgen R hR hLR).2
  apply hH.2.1 _ hm O hO
  intro x hx
  by_contra hn
  exact hx.2 ⟨x,⟨subset_closure hx.1,hn⟩,rfl⟩

theorem scott_cut_clopen_detector [RegularSpace X] (q : X → B)
    (hq : Continuous q) (hl : ScottLift q) (hc : ProperCutCover q)
    (hb : ClopenBasis B) (p r : Z) (W : Set Z)
    (hW : IsOpen W) (hp : p ∈ W) (hr : r ∉ W) :
    coTopology X Z = isTopology X Z ↔ Consonant X := by
  constructor
  · intro h
    exact consonant_cut_ascent q hq hc
      ((clopen_domain_detector hb p r W hW hp hr).mp (scott_descend q hq hl h))
  · exact consonance_all_targets

theorem open_cut_clopen_detector [RegularSpace X] (q : X → B)
    (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hc : ProperCutCover q) (hb : ClopenBasis B) (p r : Z) (W : Set Z)
    (hW : IsOpen W) (hp : p ∈ W) (hr : r ∉ W) :
    coTopology X Z = isTopology X Z ↔ Consonant X :=
  scott_cut_clopen_detector q hq (open_scottLift q hq ho hs) hc hb p r W hW hp hr

#print axioms allLifts_compact
#print axioms allLifts_exact
#print axioms scott_descend
#print axioms image_preimage_surj
#print axioms open_scottLift
#print axioms open_descend
#print axioms properCut_empty
#print axioms properCut_union
#print axioms properCut_finset
#print axioms properCut_compact
#print axioms proper_shrink
#print axioms consonant_cut_ascent
#print axioms scott_cut_clopen_detector
#print axioms open_cut_clopen_detector

end P76LocalRecovery
