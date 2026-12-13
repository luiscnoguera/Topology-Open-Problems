import DirectObservation

open Set Topology TopologicalSpace FunctionCertificates P76DirectObservation

namespace P76TraceInterior
set_option autoImplicit false
set_option warningAsError true

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

def Mask (A C : Set X) : Prop := IsOpen C ∧ IsClosed C ∧ A ⊆ C

/-- For compact A this is the inverse image of the compact code image.
The set-theoretic hull is defined even when A is noncompact. -/
def Hull (A : Set X) : Set X := {x | ∀ C : Set X, Mask A C → x ∈ C}

theorem hull_closed (A : Set X) : IsClosed (Hull A) := by
  have he : Hull A = ⋂ C : {C : Set X // Mask A C}, C.val := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr (fun C => hx C.val C.property)
    · intro hx C hC
      exact mem_iInter.mp hx ⟨C,hC⟩
  rw [he]
  exact isClosed_iInter (fun C => C.property.2.1)

def Robust (H : Set (Set X)) (A : Set X) : Set (Set X) :=
  {V | IsOpen V ∧ ∀ C : Set X, Mask A C → V ∩ C ∈ H}

/-- Scott interior as the union of all compact families contained in Robust. -/
def Core (H : Set (Set X)) (A : Set X) : Set (Set X) :=
  {V | ∃ J : Set (Set X), CompactFamily J ∧ J ⊆ Robust H A ∧ V ∈ J}

theorem core_compact (H : Set (Set X)) (A : Set X) :
    CompactFamily (Core H A) := by
  refine ⟨?_,?_,?_⟩
  · rintro V ⟨J,hJ,_,hV⟩
    exact hJ.1 V hV
  · rintro V ⟨J,hJ,hsub,hV⟩ G hG hVG
    exact ⟨J,hJ,hsub,hJ.2.1 V hV G hG hVG⟩
  · rintro C hC ⟨J,hJ,hsub,hmem⟩
    obtain ⟨F,hF,hFH⟩ := hJ.2.2 C hC hmem
    exact ⟨F,hF,J,hJ,hsub,hFH⟩

theorem core_le (H : Set (Set X)) (A : Set X) : Core H A ⊆ Robust H A := by
  rintro V ⟨J,_,hs,hV⟩
  exact hs hV

theorem core_le_original (H : Set (Set X)) (A : Set X) : Core H A ⊆ H := by
  intro V hV
  have hm := (core_le H A hV).2 univ ⟨isOpen_univ,isClosed_univ,subset_univ _⟩
  simpa using hm

def unionTranslate (J : Set (Set X)) (D : Set X) : Set (Set X) :=
  {R | IsOpen R ∧ R ∪ D ∈ J}

theorem unionTranslate_compact (J : Set (Set X)) (hJ : CompactFamily J)
    (D : Set X) (hD : IsOpen D) : CompactFamily (unionTranslate J D) := by
  classical
  refine ⟨fun R hR => hR.1,?_,?_⟩
  · intro R hR V hV hRV
    exact ⟨hV,hJ.2.1 _ hR.2 _ (hV.union hD) (union_subset_union hRV subset_rfl)⟩
  · intro C hC hmem
    let Q : Set (Set X) := insert D C
    have hQ (V : Set X) (hV : V ∈ Q) : IsOpen V := by
      rcases Set.mem_insert_iff.mp hV with rfl | hV
      · exact hD
      · exact hC V hV
    have he : ⋃₀ Q = (⋃₀ C) ∪ D := by rw [show Q = insert D C from rfl,sUnion_insert,union_comm]
    obtain ⟨F,hF,hFJ⟩ := hJ.2.2 Q hQ (he.symm ▸ hmem.2)
    let E := F.erase D
    have hEC (V : Set X) (hV : V ∈ E) : V ∈ C := by
      obtain ⟨hne,hVF⟩ := Finset.mem_erase.mp hV
      rcases Set.mem_insert_iff.mp (hF V hVF) with heq | hv
      · exact (hne heq).elim
      · exact hv
    have hEo : IsOpen (⋃₀ (↑E : Set (Set X))) :=
      isOpen_sUnion (fun V hV => hC V (hEC V hV))
    refine ⟨E,hEC,hEo,?_⟩
    apply hJ.2.1 _ hFJ _ (hEo.union hD)
    intro x hx
    obtain ⟨V,hVF,hxV⟩ := mem_sUnion.mp hx
    by_cases hVD : V = D
    · exact Or.inr (hVD ▸ hxV)
    · exact Or.inl (mem_sUnion.mpr ⟨V,Finset.mem_erase.mpr ⟨hVD,hVF⟩,hxV⟩)

/-- A finite collection of invisible pieces is removed by ONE mask.
The entire robust family need not be Scott-open. -/
theorem core_trace (H : Set (Set X)) (hH : CompactFamily H)
    (A V G : Set X) (hV : V ∈ Core H A) (hG : IsOpen G)
    (hsub : V ∩ Hull A ⊆ G) : G ∈ Core H A := by
  classical
  let J := Core H A
  have hJ : CompactFamily J := core_compact H A
  let P : Set (Set X) :=
    {D | IsOpen D ∧ IsClosed D ∧ ∀ x ∈ A, x ∉ D}
  let Q : Set (Set X) := insert G P
  have hQ (D : Set X) (hD : D ∈ Q) : IsOpen D := by
    rcases Set.mem_insert_iff.mp hD with rfl | hd
    · exact hG
    · exact hd.1
  have hcov : V ⊆ ⋃₀ Q := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact mem_sUnion.mpr ⟨G,Set.mem_insert _ _,hxG⟩
    · have hxS : x ∉ Hull A := fun h => hxG (hsub ⟨hx,h⟩)
      have hex : ∃ C : Set X, Mask A C ∧ x ∉ C := by
        by_contra hn
        apply hxS
        intro C hC
        by_contra hxc
        exact hn ⟨C,hC,hxc⟩
      obtain ⟨C,hC,hxc⟩ := hex
      have hc : Cᶜ ∈ P := ⟨hC.2.1.isOpen_compl,hC.1.isClosed_compl,
        fun y hy hbad => hbad (hC.2.2 hy)⟩
      exact mem_sUnion.mpr ⟨Cᶜ,Set.mem_insert_of_mem _ hc,hxc⟩
  have hQJ : ⋃₀ Q ∈ J := hJ.2.1 V hV _ (isOpen_sUnion hQ) hcov
  obtain ⟨F,hF,hFJ⟩ := hJ.2.2 Q hQ hQJ
  let E := F.erase G
  have hEP (D : Set X) (hD : D ∈ E) : D ∈ P := by
    obtain ⟨hne,hDF⟩ := Finset.mem_erase.mp hD
    rcases Set.mem_insert_iff.mp (hF D hDF) with heq | hd
    · exact (hne heq).elim
    · exact hd
  let D : Set X := ⋃₀ (↑E : Set (Set X))
  obtain ⟨hDo,hDc⟩ := finite_clopen_union E (fun T hT => ⟨(hEP T hT).1,(hEP T hT).2.1⟩)
  have hDa : ∀ x ∈ A, x ∉ D := by
    intro x hx hxd
    obtain ⟨T,hT,hxt⟩ := mem_sUnion.mp hxd
    exact (hEP T hT).2.2 x hx hxt
  have hGD : G ∪ D ∈ J := by
    apply hJ.2.1 _ hFJ _ (hG.union hDo)
    intro x hx
    obtain ⟨T,hTF,hxT⟩ := mem_sUnion.mp hx
    by_cases hTG : T = G
    · exact Or.inl (hTG ▸ hxT)
    · exact Or.inr (mem_sUnion.mpr ⟨T,Finset.mem_erase.mpr ⟨hTG,hTF⟩,hxT⟩)
  let J' := unionTranslate J D
  have hJ' : CompactFamily J' := unionTranslate_compact J hJ D hDo
  have hJ'R : J' ⊆ Robust H A := by
    intro R hR
    refine ⟨hR.1,?_⟩
    intro C hC
    have hmask : Mask A (C \ D) :=
      ⟨IsOpen.sdiff hC.1 hDc,IsClosed.sdiff hC.2.1 hDo,
        fun x hx => ⟨hC.2.2 hx,hDa x hx⟩⟩
    have hm := (core_le H A hR.2).2 (C \ D) hmask
    apply hH.2.1 _ hm _ (hR.1.inter hC.1)
    rintro x ⟨hx,hxc,hxd⟩
    rcases hx with hxr | hxd'
    · exact ⟨hxr,hxc⟩
    · exact (hxd hxd').elim
  exact ⟨J',hJ',hJ'R,hG,hGD⟩

/-- Generic restriction of a trace-saturated Scott family to a subspace. -/
def TraceFamily (J : Set (Set X)) (S : Set X) : Set (Set S) :=
  {O | ∃ G ∈ J, (Subtype.val : S → X) ⁻¹' G = O}

def TraceStable (J : Set (Set X)) (S : Set X) : Prop :=
  ∀ V ∈ J, ∀ G : Set X, IsOpen G → V ∩ S ⊆ G → G ∈ J

theorem trace_exact (J : Set (Set X)) (S : Set X) (hs : TraceStable J S)
    (G : Set X) (hG : IsOpen G) :
    (Subtype.val : S → X) ⁻¹' G ∈ TraceFamily J S ↔ G ∈ J := by
  constructor
  · rintro ⟨V,hV,he⟩
    apply hs V hV G hG
    rintro x ⟨hxV,hxS⟩
    let y : S := ⟨x,hxS⟩
    have hy : y ∈ (Subtype.val : S → X) ⁻¹' V := hxV
    rw [he] at hy
    exact hy
  · intro h
    exact ⟨G,h,rfl⟩

theorem traceFamily_compact (J : Set (Set X)) (hJ : CompactFamily J)
    (S : Set X) (hs : TraceStable J S) :
    CompactFamily (TraceFamily J S) := by
  classical
  let j : S → X := Subtype.val
  refine ⟨?_,?_,?_⟩
  · rintro O ⟨G,hG,rfl⟩
    exact (hJ.1 G hG).preimage continuous_subtype_val
  · intro O hO P hP hOP
    obtain ⟨G,hG,he⟩ := isOpen_induced_iff.mp hP
    obtain ⟨V,hV,heV⟩ := hO
    refine ⟨G,?_,he⟩
    apply hs V hV G hG
    rintro x ⟨hxV,hxS⟩
    let y : S := ⟨x,hxS⟩
    have hy : y ∈ j ⁻¹' V := hxV
    have hyO : y ∈ O := heV ▸ hy
    have hyP := hOP hyO
    change y ∈ (Subtype.val : S → X) ⁻¹' G
    rwa [he]
  · intro C hC hmem
    let Q : Set (Set X) := {G | IsOpen G ∧ j ⁻¹' G ∈ C}
    have hQ (G : Set X) (hG : G ∈ Q) : IsOpen G := hG.1
    have he : j ⁻¹' ⋃₀ Q = ⋃₀ C := by
      ext x
      constructor
      · intro hx
        obtain ⟨G,hG,hxG⟩ := mem_sUnion.mp hx
        exact mem_sUnion.mpr ⟨j ⁻¹' G,hG.2,hxG⟩
      · intro hx
        obtain ⟨O,hO,hxO⟩ := mem_sUnion.mp hx
        obtain ⟨G,hG,heG⟩ := isOpen_induced_iff.mp (hC O hO)
        have hGC : j ⁻¹' G ∈ C := heG.symm ▸ hO
        have hxG : x ∈ (Subtype.val : S → X) ⁻¹' G := by
          rwa [heG]
        exact mem_sUnion.mpr ⟨G,⟨hG,hGC⟩,hxG⟩
    have hQJ : ⋃₀ Q ∈ J := (trace_exact J S hs _ (isOpen_sUnion hQ)).mp (he.symm ▸ hmem)
    obtain ⟨F,hF,hFJ⟩ := hJ.2.2 Q hQ hQJ
    let E : Finset (Set S) := F.image (fun G => j ⁻¹' G)
    have hEC (O : Set S) (hO : O ∈ E) : O ∈ C := by
      obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hO
      exact (hF G hG).2
    refine ⟨E,hEC,⋃₀ (↑F : Set (Set X)),hFJ,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨G,hGF,hxG⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨j ⁻¹' G,Finset.mem_image.mpr ⟨G,hGF,rfl⟩,hxG⟩
    · intro hx
      obtain ⟨O,hOE,hxO⟩ := mem_sUnion.mp hx
      obtain ⟨G,hGF,rfl⟩ := Finset.mem_image.mp hOE
      exact mem_sUnion.mpr ⟨G,hGF,hxO⟩

theorem trace_recover (H : Set (Set X)) (hH : CompactFamily H)
    (A U : Set X) (hU : U ∈ Core H A) (hS : Consonant (Hull A)) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ G : Set X, IsOpen G → K ⊆ G → G ∈ H := by
  let S := Hull A
  let J := Core H A
  let j : S → X := Subtype.val
  let T := TraceFamily J S
  have hJ : CompactFamily J := core_compact H A
  have hstable : TraceStable J S := fun V hV G hG hVG => core_trace H hH A V G hV hG hVG
  have hT : CompactFamily T := traceFamily_compact J hJ S hstable
  have hU' : j ⁻¹' U ∈ T := ⟨U,hU,rfl⟩
  obtain ⟨K,hK,hKU,hgen⟩ := hS T hT _ hU'
  refine ⟨j '' K,hK.image continuous_subtype_val,?_,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    exact hKU hy
  · intro G hG hKG
    have hsub : K ⊆ j ⁻¹' G := fun y hy => hKG ⟨y,hy,rfl⟩
    have htr := hgen _ (hG.preimage continuous_subtype_val) hsub
    exact core_le_original H A ((trace_exact J S hstable G hG).mp htr)

/-- The standard joint Scott intersection condition at (U,top). -/
def MeetTop (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ H : Set (Set X), CompactFamily H → ∀ U ∈ H,
    ∃ J M : Set (Set X), CompactFamily J ∧ CompactFamily M ∧
      U ∈ J ∧ (univ : Set X) ∈ M ∧
      ∀ V ∈ J, ∀ O ∈ M, V ∩ O ∈ H

def TraceConsonant (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsCompact A → Consonant (Hull A)

theorem meet_top_of_consonant (h : Consonant X) : MeetTop X := by
  intro H hH U hU
  obtain ⟨K,hK,hKU,hgen⟩ := h H hH U hU
  let J : Set (Set X) := {V | IsOpen V ∧ K ⊆ V}
  have hJ : CompactFamily J := by
    classical
    refine ⟨fun V hV => hV.1,?_,?_⟩
    · intro V hV O hO hVO
      exact ⟨hO,hV.2.trans hVO⟩
    · intro C hC hmem
      have hcov : K ⊆ ⋃ V : C, V.val := by
        intro x hx
        obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp (hmem.2 hx)
        exact mem_iUnion.mpr ⟨⟨V,hV⟩,hxV⟩
      obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun V : C => V.val)
        (fun V => hC V.val V.property) hcov
      let E : Finset (Set X) := F.image Subtype.val
      have hEC (V : Set X) (hV : V ∈ E) : V ∈ C := by
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hV
        exact v.property
      refine ⟨E,hEC,isOpen_sUnion (fun V hV => hC V (hEC V hV)),?_⟩
      intro x hx
      obtain ⟨V,hVF,hxV⟩ := mem_iUnion₂.mp (hF hx)
      exact mem_sUnion.mpr ⟨V.val,Finset.mem_image.mpr ⟨V,hVF,rfl⟩,hxV⟩
  refine ⟨J,J,hJ,hJ,⟨hH.1 U hU,hKU⟩,⟨isOpen_univ,subset_univ _⟩,?_⟩
  intro V hV O hO
  exact hgen _ (hV.1.inter hO.1) (subset_inter hV.2 hO.2)

theorem trace_activation (hM : MeetTop X) (ht : ConstantClopenTests X)
    (H : Set (Set X)) (hH : CompactFamily H) (U : Set X) (hU : U ∈ H) :
    ∃ A : Set X, IsCompact A ∧ U ∈ Core H A := by
  obtain ⟨J,M,hJ,hM',hUJ,hYM,hjoint⟩ := hM H hH U hU
  obtain ⟨A,hA,hobs⟩ := ht M hM' univ hYM
  refine ⟨A,hA,J,hJ,?_,hUJ⟩
  intro V hV
  refine ⟨hJ.1 V hV,?_⟩
  intro C hC
  have hcM : C ∈ M := by
    simpa using hobs C hC.1 hC.2.1 hC.2.2
  exact hjoint V hV C hcM

theorem trace_detector (hM : MeetTop X) (hT : TraceConsonant X)
    (p r : Z) (D : Set Z) (hD : IsOpen D) (hp : p ∈ D) (hr : r ∉ D) :
    coTopology X Z = isTopology X Z ↔ Consonant X := by
  constructor
  · intro hz H hH U hU
    have ht : ConstantClopenTests X :=
      fun J hJ V hV => constant_clopen_test J hJ V hV p r D hD hp hr hz
    obtain ⟨A,hA,hcore⟩ := trace_activation hM ht H hH U hU
    exact trace_recover H hH A U hcore (hT A hA)
  · exact consonance_all_targets

#print axioms hull_closed
#print axioms core_compact
#print axioms core_le
#print axioms core_le_original
#print axioms unionTranslate_compact
#print axioms core_trace
#print axioms trace_exact
#print axioms traceFamily_compact
#print axioms trace_recover
#print axioms meet_top_of_consonant
#print axioms trace_activation
#print axioms trace_detector

end P76TraceInterior
