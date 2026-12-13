import RelationalCertificates

namespace P80Return
open Set
open FunctionCertificates
universe u v
variable {X : Type u} {L : Type v} [TopologicalSpace X] [TopologicalSpace L]

def Cozero (U : Set X) : Prop :=
  ∃ f : X → ℝ, Continuous f ∧ U = {x | 0 < f x}

def Generators (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ H : Set (Set X), CompactFamily H → ∀ U ∈ H, Cozero U →
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ V : Set X, Cozero V → K ⊆ V → V ∈ H

def ReturnCover (p : L → X) (D : Set L) : Prop :=
  ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) →
    D ⊆ p ⁻¹' ⋃₀ C →
      ∃ F : Finset (Set X), (∀ U ∈ F, U ∈ C) ∧ D ⊆ p ⁻¹' ⋃₀ (↑F : Set (Set X))

def ReturnPatch (p : L → X) (D : Set L) : Prop :=
  IsOpen D ∧ IsClosed D ∧ ReturnCover p D

omit [TopologicalSpace L] in
theorem returnCover_iff_image_compact (p : L → X) (D : Set L) :
    ReturnCover p D ↔ IsCompact (p '' D) := by
  classical
  constructor
  · intro h
    apply isCompact_iff_finite_subcover.mpr
    intro I U hU hcov
    let C : Set (Set X) := range U
    have hC : ∀ V ∈ C, IsOpen V := by
      rintro V ⟨i,rfl⟩
      exact hU i
    have hDC : D ⊆ p ⁻¹' ⋃₀ C := by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov ⟨x,hx,rfl⟩)
      exact mem_sUnion.mpr ⟨U i,⟨i,rfl⟩,hi⟩
    obtain ⟨F,hF,hFD⟩ := h C hC hDC
    have hr (V : F) : ∃ i : I, U i = V.val := hF V.val V.property
    choose pick hp using hr
    refine ⟨F.attach.image pick,?_⟩
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨V,hVF,hxV⟩ := mem_sUnion.mp (hFD hx)
    let v : F := ⟨V,hVF⟩
    refine mem_iUnion.mpr ⟨pick v,mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,rfl⟩,?_⟩⟩
    rw [hp v]
    exact hxV
  · intro h C hC hD
    have hcov : p '' D ⊆ ⋃ V : C, V.val := by
      rintro y ⟨x,hx,rfl⟩
      obtain ⟨V,hVC,hxV⟩ := mem_sUnion.mp (hD hx)
      exact mem_iUnion.mpr ⟨⟨V,hVC⟩,hxV⟩
    obtain ⟨F,hF⟩ := h.elim_finite_subcover (fun V : C => V.val)
      (fun V => hC V.val V.property) hcov
    refine ⟨F.image Subtype.val,?_,?_⟩
    · intro V hV
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hV
      exact v.property
    · intro x hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp (hF ⟨x,hx,rfl⟩)
      obtain ⟨hvF,hxv⟩ := mem_iUnion.mp hv
      exact mem_sUnion.mpr ⟨v.val,Finset.mem_image.mpr ⟨v,hvF,rfl⟩,hxv⟩

def PatchFinite (p : L → X) (F : Finset (Set L)) (U : Set X) : Prop :=
  ∀ D ∈ F, ReturnPatch p D ∧ D ⊆ p ⁻¹' U

def PatchAdherent (p : L → X) (B : Set (Set X)) (U : Set X) : Prop :=
  ∀ F : Finset (Set L), PatchFinite p F U →
    ∃ V ∈ B, ∀ D ∈ F, D ⊆ p ⁻¹' V

def ScottAdherent (B : Set (Set X)) (U : Set X) : Prop :=
  ∀ H : Set (Set X), CompactFamily H → U ∈ H → ∃ V ∈ B, V ∈ H

def QReturn (p : L → X) : Prop :=
  Continuous p ∧ Function.Surjective p ∧
    ∀ B : Set (Set X), (∀ V ∈ B, Cozero V) → ∀ U : Set X, Cozero U →
      PatchAdherent p B U → ScottAdherent B U

def LocalLift (p : L → X) : Prop :=
  ∀ H : Set (Set X), CompactFamily H → ∀ U ∈ H, Cozero U →
    ∃ F : Finset (Set L), PatchFinite p F U ∧
      ∀ V : Set X, Cozero V → (∀ D ∈ F, D ⊆ p ⁻¹' V) → V ∈ H

theorem qreturn_iff_local (p : L → X) :
    QReturn p ↔ Continuous p ∧ Function.Surjective p ∧ LocalLift p := by
  classical
  constructor
  · rintro ⟨hp,hs,h⟩
    refine ⟨hp,hs,?_⟩
    intro H hH U hUH hU
    by_contra hn
    let B : Set (Set X) := {V | Cozero V ∧ V ∉ H}
    have had : PatchAdherent p B U := by
      intro F hF
      by_contra hn'
      apply hn
      refine ⟨F,hF,?_⟩
      intro V hV htest
      by_contra hnot
      exact hn' ⟨V,⟨hV,hnot⟩,htest⟩
    obtain ⟨V,hVB,hVH⟩ := h B (fun _ hV => hV.1) U hU had H hH hUH
    exact hVB.2 hVH
  · rintro ⟨hp,hs,h⟩
    refine ⟨hp,hs,?_⟩
    intro B hB U hU had H hH hUH
    obtain ⟨F,hF,hgen⟩ := h H hH U hUH hU
    obtain ⟨V,hVB,hV⟩ := had F hF
    exact ⟨V,hVB,hgen V (hB V hVB) hV⟩

theorem finite_patch_recovery (p : L → X) (F : Finset (Set L)) (U : Set X)
    (hF : PatchFinite p F U) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ V : Set X, K ⊆ V → ∀ D ∈ F, D ⊆ p ⁻¹' V := by
  let K : Set X := ⋃ D ∈ F, p '' D
  have hK : IsCompact K := F.isCompact_biUnion
    (fun D hD => (returnCover_iff_image_compact p D).mp (hF D hD).1.2.2)
  refine ⟨K,hK,?_,?_⟩
  · intro x hx
    obtain ⟨D,hD⟩ := mem_iUnion.mp hx
    obtain ⟨hDF,hxD⟩ := mem_iUnion.mp hD
    obtain ⟨y,hy,rfl⟩ := hxD
    exact (hF D hDF).2 hy
  · intro V hKV D hDF y hy
    exact hKV (mem_iUnion.mpr ⟨D,mem_iUnion.mpr ⟨hDF,⟨y,hy,rfl⟩⟩⟩)

theorem generators_of_qreturn (p : L → X) (h : QReturn p) : Generators X := by
  intro H hH U hUH hU
  obtain ⟨F,hF,hgen⟩ := (qreturn_iff_local p).mp h |>.2.2 H hH U hUH hU
  obtain ⟨K,hK,hKU,hrec⟩ := finite_patch_recovery p F U hF
  exact ⟨K,hK,hKU,fun V hV hKV => hgen V hV (hrec V hKV)⟩

theorem qreturn_of_clopen_lifts (p : L → X) (hp : Continuous p)
    (hs : Function.Surjective p)
    (hl : ∀ K : Set X, IsCompact K →
      ∃ D : Set L, IsOpen D ∧ IsClosed D ∧ p '' D = K)
    (h : Generators X) : QReturn p := by
  classical
  apply (qreturn_iff_local p).mpr
  refine ⟨hp,hs,?_⟩
  intro H hH U hUH hU
  obtain ⟨K,hK,hKU,hgen⟩ := h H hH U hUH hU
  obtain ⟨D,hDo,hDc,hDK⟩ := hl K hK
  have hret : ReturnPatch p D := ⟨hDo,hDc,
    (returnCover_iff_image_compact p D).mpr (hDK.symm ▸ hK)⟩
  refine ⟨{D},?_,?_⟩
  · intro E hE
    have he : E = D := Finset.mem_singleton.mp hE
    subst E
    exact ⟨hret,fun x hx => hKU (hDK ▸ (show p x ∈ p '' D from ⟨x,hx,rfl⟩))⟩
  · intro V hV htest
    apply hgen V hV
    rw [← hDK]
    rintro x ⟨y,hy,rfl⟩
    exact htest D (Finset.mem_singleton_self _) hy

structure Labels (X : Type u) where
  val : X

instance : TopologicalSpace (Labels X) := ⊥
instance : DiscreteTopology (Labels X) := ⟨rfl⟩

theorem discrete_source (h : Generators X) :
    QReturn (Labels.val : Labels X → X) := by
  apply qreturn_of_clopen_lifts _ continuous_of_discreteTopology
  · intro x
    exact ⟨⟨x⟩,rfl⟩
  · intro K _
    refine ⟨Labels.val ⁻¹' K,isOpen_discrete _,isClosed_discrete _,?_⟩
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x⟩,hx,rfl⟩
  · exact h

structure Presentation (X : Type u) [TopologicalSpace X] where
  source : Type u
  topology : TopologicalSpace source
  regular : @RegularSpace source topology
  localCompact : @LocallyCompactSpace source topology
  map : source → X
  good : @QReturn X source _ topology map

theorem generators_iff_presentation : Generators X ↔ Nonempty (Presentation X) := by
  constructor
  · intro h
    exact ⟨⟨Labels X,inferInstance,inferInstance,inferInstance,Labels.val,discrete_source h⟩⟩
  · rintro ⟨P⟩
    letI : TopologicalSpace P.source := P.topology
    exact generators_of_qreturn P.map P.good

omit [TopologicalSpace L] in
theorem cozero_saturated (r : X → L) (hr : ∀ f : X → ℝ, Continuous f →
    ∀ x y, r x = r y → f x = f y) {U : Set X} (hU : Cozero U)
    {K S : Set X} (hdom : r '' K ⊆ r '' S) (hS : S ⊆ U) : K ⊆ U := by
  obtain ⟨f,hf,hU⟩ := hU
  intro x hx
  obtain ⟨y,hy,he⟩ := hdom ⟨x,hx,rfl⟩
  have hyU := hS hy
  rw [hU] at hyU ⊢
  change 0 < f x
  change 0 < f y at hyU
  rw [hr f hf x y he.symm]
  exact hyU

theorem cozero_preimage {f : X → ℝ} (hf : Continuous f) {W : Set ℝ}
    (hW : IsOpen W) : Cozero (f ⁻¹' W) := by
  classical
  by_cases he : W = univ
  · refine ⟨fun _ => 1,continuous_const,?_⟩
    rw [he]
    ext x
    simp
  · have hn : Wᶜ.Nonempty := by
      by_contra h
      apply he
      apply eq_univ_of_forall
      intro x
      by_contra hx
      exact h ⟨x,hx⟩
    refine ⟨fun x => Metric.infDist (f x) Wᶜ,
      (Metric.continuous_infDist_pt _).comp hf,?_⟩
    ext x
    change f x ∈ W ↔ 0 < Metric.infDist (f x) Wᶜ
    rw [← Metric.infDist_pos_iff_not_mem_closure hn,hW.isClosed_compl.closure_eq]
    simp

theorem cozero_cutoff {K V : Set X} (hK : IsCompact K) (hV : Cozero V)
    (hKV : K ⊆ V) :
    ∃ b : X → ℝ, Continuous b ∧ (∀ x ∈ K, b x = 1) ∧ (∀ x ∉ V, b x = 0) := by
  classical
  obtain ⟨v,hv,hVe⟩ := hV
  by_cases hn : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn hv.continuousOn
    let m := v x
    have hm : 0 < m := by
      have h := hKV hx
      rw [hVe] at h
      exact h
    refine ⟨fun y => min 1 (max 0 (v y / m)),
      continuous_const.min (continuous_const.max (hv.div_const m)),?_,?_⟩
    · intro y hy
      have hle : m ≤ v y := hmin hy
      have hdiv : 1 ≤ v y / m := (le_div_iff₀ hm).2 (by simpa using hle)
      exact min_eq_left (hdiv.trans (le_max_right _ _))
    · intro y hy
      have hle : v y ≤ 0 := by
        rw [hVe] at hy
        exact le_of_not_gt hy
      change min (1 : ℝ) (max 0 (v y / m)) = 0
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hm.le)]
      norm_num
  · refine ⟨fun _ => 0,continuous_const,?_,fun _ _ => rfl⟩
    intro x hx
    exact (hn ⟨x,hx⟩).elim

theorem positive_threshold {u : X → ℝ} (hu : Continuous u)
    {H : Set (Set X)} (hH : CompactFamily H)
    (hU : {x | 0 < u x} ∈ H) :
    ∃ d : ℝ, 0 < d ∧ {x | d < u x} ∈ H := by
  classical
  let C : Set (Set X) := range (fun d : {d : ℝ // 0 < d} => {x | d.val < u x})
  have hC : ∀ V ∈ C, IsOpen V := by
    rintro V ⟨d,rfl⟩
    exact isOpen_lt continuous_const hu
  have he : ⋃₀ C = {x | 0 < u x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨V,⟨d,rfl⟩,hxd⟩ := mem_sUnion.mp hx
      exact d.property.trans hxd
    · intro hx
      change 0 < u x at hx
      let d : {d : ℝ // 0 < d} := ⟨u x / 2,by linarith⟩
      refine mem_sUnion.mpr ⟨{y | d.val < u y},⟨d,rfl⟩,?_⟩
      change u x / 2 < u x
      linarith
  obtain ⟨F,hF,hFH⟩ := hH.2.2 C hC (he.symm ▸ hU)
  have hsmall : ∀ G : Finset (Set X), (∀ V ∈ G, V ∈ C) →
      ∃ d : ℝ, 0 < d ∧ ⋃₀ (↑G : Set (Set X)) ⊆ {x | d < u x} := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1,by norm_num,by simp⟩
    | @insert V G hVG ih =>
      intro hg
      obtain ⟨d,hd,hdG⟩ := ih (fun T hT => hg T (Finset.mem_insert_of_mem hT))
      obtain ⟨e,heV⟩ := hg V (Finset.mem_insert_self _ _)
      refine ⟨min d e.val,lt_min hd e.property,?_⟩
      intro x hx
      obtain ⟨T,hT,hxT⟩ := mem_sUnion.mp hx
      rcases Finset.mem_insert.mp hT with rfl | hTG
      · rw [← heV] at hxT
        exact (min_le_right d e.val).trans_lt hxT
      · exact (min_le_left d e.val).trans_lt (hdG (mem_sUnion.mpr ⟨T,hTG,hxT⟩))
  obtain ⟨d,hd,hdF⟩ := hsmall F hF
  exact ⟨d,hd,hH.2.1 _ hFH _ (isOpen_lt continuous_const hu) hdF⟩

theorem generators_of_compresses (h : Compresses X ℝ) : Generators X := by
  classical
  intro H hH U hUH hU
  obtain ⟨u,hu,hUe⟩ := hU
  rw [hUe] at hUH
  obtain ⟨d,hd,hdH⟩ := positive_threshold hu hH hUH
  let f : X → ℝ := fun x => max (u x - d) 0
  have hf : Continuous f := (hu.sub continuous_const).max continuous_const
  have hfe : f ⁻¹' Ioi 0 = {x | d < u x} := by
    ext x
    change 0 < max (u x - d) 0 ↔ d < u x
    simp [lt_max_iff,sub_pos]
  obtain ⟨F,hF,hcert⟩ := h H hH (Ioi 0) isOpen_Ioi f hf (hfe.symm ▸ hdH)
  let K : Set X := (⋃ t ∈ F, t.1) ∩ {x | d ≤ u x}
  have hK : IsCompact K := (F.isCompact_biUnion (fun t ht => (hF t ht).1)).inter_right
    (isClosed_le continuous_const hu)
  have hKU : K ⊆ U := by
    intro x hx
    rw [hUe]
    exact hd.trans_le hx.2
  refine ⟨K,hK,hKU,?_⟩
  intro V hV hKV
  obtain ⟨b,hb,hbK,hbV⟩ := cozero_cutoff hK hV hKV
  let g : X → ℝ := fun x => b x * f x
  have hg : Continuous g := hb.mul hf
  have htests : ∀ t ∈ F, MapsTo g t.1 t.2 := by
    intro t ht x hx
    have hfmem := (hF t ht).2.2 hx
    have he : g x = f x := by
      change b x * f x = f x
      by_cases hxu : d ≤ u x
      · have hxK : x ∈ K := ⟨mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨ht,hx⟩⟩,hxu⟩
        rw [hbK x hxK,one_mul]
      · have hz : f x = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge hxu))
        rw [hz,mul_zero]
    rwa [he]
  have hgH := hcert g hg htests
  apply hH.2.1 _ hgH _ 
  · obtain ⟨v,hv,hVe⟩ := hV
    rw [hVe]
    exact isOpen_lt continuous_const hv
  · intro x hx
    by_contra hnot
    have hz : g x = 0 := by
      change b x * f x = 0
      rw [hbV x hnot,zero_mul]
    change 0 < g x at hx
    rw [hz] at hx
    exact (lt_irrefl _ hx)

theorem compresses_of_generators (h : Generators X) : Compresses X ℝ := by
  classical
  intro H hH W hW f hf hmem
  obtain ⟨K,hK,hKU,hgen⟩ := h H hH _ hmem (cozero_preimage hf hW)
  refine ⟨{(K,W)},?_,?_⟩
  · intro t ht
    rcases Finset.mem_singleton.mp ht with rfl
    exact ⟨hK,hW,hKU⟩
  · intro g hg htest
    exact hgen _ (cozero_preimage hg hW) (htest (K,W) (Finset.mem_singleton_self _))

theorem P80_book :
    coTopology X ℝ = isTopology X ℝ ↔ Nonempty (Presentation X) := by
  rw [← compresses_iff_topologies]
  exact ⟨fun h => generators_iff_presentation.mp (generators_of_compresses h),
    fun h => compresses_of_generators (generators_iff_presentation.mpr h)⟩

-- Independently recompiled exact terms for the trusted detector goals.
theorem detector_image_union (p : L → X) (hp : Continuous p)
    {K M : Set L} (hK : IsCompact K) (hM : IsCompact M) :
    IsCompact (p '' (K ∪ M)) :=
  (hK.union hM).image hp

omit [TopologicalSpace L] in
theorem detector_finite_union {I : Type*} (F : Finset I) (K : I → Set X)
    (h : ∀ i ∈ F, IsCompact (K i)) :
    IsCompact (⋃ i ∈ F, K i) :=
  F.isCompact_biUnion h

theorem detector_discrete_cont [DiscreteTopology L] (p : L → X) :
    Continuous p :=
  continuous_of_discreteTopology

omit [TopologicalSpace X] [TopologicalSpace L] in
theorem detector_saturation_manual (r : X → L) {K S : Set X}
    (h : r '' K ⊆ r '' S) : K ⊆ r ⁻¹' (r '' S) := by
  intro x hx
  exact h ⟨x,hx,rfl⟩

#print axioms detector_image_union
#print axioms detector_finite_union
#print axioms detector_discrete_cont
#print axioms detector_saturation_manual
#print axioms returnCover_iff_image_compact
#print axioms qreturn_iff_local
#print axioms finite_patch_recovery
#print axioms generators_of_qreturn
#print axioms qreturn_of_clopen_lifts
#print axioms discrete_source
#print axioms generators_iff_presentation
#print axioms cozero_saturated
#print axioms cozero_preimage
#print axioms cozero_cutoff
#print axioms positive_threshold
#print axioms generators_of_compresses
#print axioms compresses_of_generators
#print axioms P80_book
end P80Return
