import P1004

/-! P1012: the weak compact-approximation property detects nonclosed
sets, whereas the strong property gives closure in one step. -/
namespace CompactApprox
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [TopologicalSpace X]

def Step (A : Set X) : Set X :=
  {x | ∃ B : Set X, B ⊆ A ∧ IsCompact (closure B) ∧ x ∈ closure B}

def WeakAC (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ¬ IsClosed A → ∃ x, x ∈ Step A ∧ x ∉ A

def AC (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, closure A ⊆ Step A

theorem step_mono {A B : Set X} (h : A ⊆ B) : Step A ⊆ Step B := by
  rintro x ⟨C,hC,hK,hx⟩
  exact ⟨C,hC.trans h,hK,hx⟩

theorem step_subset_closure (A : Set X) : Step A ⊆ closure A := by
  rintro x ⟨B,hB,_,hx⟩
  exact closure_mono hB hx

theorem subset_step [T1Space X] (A : Set X) : A ⊆ Step A := by
  intro x hx
  refine ⟨{x},Set.singleton_subset_iff.mpr hx,?_,subset_closure (Set.mem_singleton x)⟩
  rw [isClosed_singleton.closure_eq]
  exact isCompact_singleton

theorem closed_of_step_subset (h : WeakAC X) (A : Set X)
    (hA : Step A ⊆ A) : IsClosed A := by
  by_contra hc
  obtain ⟨x,hx,hn⟩ := h A hc
  exact hn (hA hx)

theorem ac_iff_idempotent [T1Space X] (h : WeakAC X) :
    AC X ↔ ∀ A : Set X, Step (Step A) ⊆ Step A := by
  constructor
  · intro hac A
    have he : Step A = closure A :=
      (step_subset_closure A).antisymm (hac A)
    rw [he]
    exact (step_subset_closure (closure A)).trans (by rw [closure_closure])
  · intro hid A
    have hc := closed_of_step_subset h (Step A) (hid A)
    exact closure_minimal (subset_step A) hc

theorem step_compact_tests [T2Space X] (A : Set X) (x : X) :
    x ∈ Step A ↔ ∃ K : Set X, IsCompact K ∧ x ∈ closure (A ∩ K) := by
  constructor
  · rintro ⟨B,hB,hK,hx⟩
    have hsub : B ⊆ A ∩ closure B := fun y hy => ⟨hB hy,subset_closure hy⟩
    exact ⟨closure B,hK,closure_mono hsub hx⟩
  · rintro ⟨K,hK,hx⟩
    refine ⟨A ∩ K,Set.inter_subset_left,?_,hx⟩
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal Set.inter_subset_right hK.isClosed)

theorem weakAC_iff_compact_closed_tests [T2Space X] :
    WeakAC X ↔ ∀ A : Set X,
      (∀ K : Set X, IsCompact K → closure (A ∩ K) ⊆ A) → IsClosed A := by
  constructor
  · intro h A htest
    apply closed_of_step_subset h A
    intro x hx
    obtain ⟨K,hK,hxK⟩ := (step_compact_tests A x).mp hx
    exact htest K hK hxK
  · intro h A hA
    by_contra hn
    apply hA
    apply h A
    intro K hK x hx
    by_contra hnx
    exact hn ⟨x,(step_compact_tests A x).mpr ⟨K,hK,hx⟩,hnx⟩

def CountStep (A : Set X) : Set X :=
  {x | ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ x ∈ closure B}

theorem countStep_idempotent (A : Set X) : CountStep (CountStep A) ⊆ CountStep A := by
  classical
  rintro x ⟨B,hB,hcnt,hx⟩
  letI : Countable B := hcnt.to_subtype
  have hw (y : B) : ∃ C : Set X, C ⊆ A ∧ C.Countable ∧ y.val ∈ closure C :=
    hB y.property
  choose C hCA hCcnt hCcl using hw
  let U : Set X := ⋃ y : B, C y
  refine ⟨U,?_,Set.countable_iUnion hCcnt,?_⟩
  · intro z hz
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hz
    exact hCA y hy
  · have hsub : B ⊆ closure U := by
      intro y hy
      exact closure_mono (Set.subset_iUnion C ⟨y,hy⟩) (hCcl ⟨y,hy⟩)
    exact (closure_minimal hsub isClosed_closure) hx

def OmegaBounded (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ B : Set X, B.Countable → IsCompact (closure B)

def CompactCountTight (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ B : Set X, B ⊆ K →
    ∀ x ∈ closure B, x ∈ CountStep B

theorem step_eq_countStep (hb : OmegaBounded X) (ht : CompactCountTight X)
    (A : Set X) : Step A = CountStep A := by
  ext x
  constructor
  · rintro ⟨B,hB,hK,hx⟩
    obtain ⟨C,hC,hcnt,hcl⟩ := ht (closure B) hK B subset_closure x hx
    exact ⟨C,hC.trans hB,hcnt,hcl⟩
  · rintro ⟨B,hB,hcnt,hx⟩
    exact ⟨B,hB,hb B hcnt,hx⟩

theorem weakAC_omegaBounded_countTight [T1Space X]
    (h : WeakAC X) (hb : OmegaBounded X) (ht : CompactCountTight X) :
    AC X := by
  apply (ac_iff_idempotent h).mpr
  intro A
  rw [step_eq_countStep hb ht (Step A),step_eq_countStep hb ht A]
  exact countStep_idempotent A

theorem compact_count_tightness_of_weakAC [T1Space X]
    (h : WeakAC X) (ht : CompactCountTight X) :
    ∀ A : Set X, closure A ⊆ CountStep A := by
  intro A
  have hs : Step (CountStep A) ⊆ CountStep A := by
    rintro x ⟨B,hB,hK,hx⟩
    obtain ⟨C,hCB,hCcnt,hCcl⟩ := ht (closure B) hK B subset_closure x hx
    apply countStep_idempotent A
    exact ⟨C,hCB.trans hB,hCcnt,hCcl⟩
  have hc := closed_of_step_subset h (CountStep A) hs
  apply closure_minimal _ hc
  intro x hx
  exact ⟨{x},Set.singleton_subset_iff.mpr hx,Set.countable_singleton x,subset_closure (Set.mem_singleton x)⟩

#print axioms ac_iff_idempotent
#print axioms weakAC_iff_compact_closed_tests
#print axioms countStep_idempotent
#print axioms weakAC_omegaBounded_countTight
#print axioms compact_count_tightness_of_weakAC
end CompactApprox


namespace OrdinalPlank
open Set Topology Order
noncomputable section
abbrev O := Ordinal.{0}
def p : O := (Cardinal.aleph 1).ord
def q : O := Ordinal.omega0
abbrev Z := O × O
def P : Set Z := {z | z.1 ≤ p ∧ z.2 ≤ q ∧ (z.1 < p ∨ z.2=q)}
abbrev X := P
def rows : Set Z := Iio p ×ˢ Iio q
def topRow : Set Z := Iic p ×ˢ {q}
def strip (b : O) : Set Z := Iic b ×ˢ Iic q
def corner : X := ⟨(p,q),le_rfl,le_rfl,Or.inr rfl⟩
def A : Set X := Subtype.val ⁻¹' rows

theorem p_limit : Ordinal.IsLimit p :=
  Cardinal.isLimit_ord (Cardinal.aleph0_le_aleph _)

theorem compact_Iic_O (b : O) : IsCompact (Iic b) := by
  simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : O)) (b := b))

theorem compact_strip (b : O) : IsCompact (strip b) :=
  (compact_Iic_O b).prod (compact_Iic_O q)

theorem compact_topRow : IsCompact topRow :=
  (compact_Iic_O p).prod isCompact_singleton

theorem strip_subset (b : O) (hb : b<p) : strip b ⊆ P := by
  intro z hz
  exact ⟨hz.1.trans hb.le,hz.2,Or.inl (hz.1.trans_lt hb)⟩

theorem topRow_subset : topRow ⊆ P := by
  intro z hz
  have he : z.2=q := hz.2
  exact ⟨hz.1,he.le,Or.inr he⟩

theorem rows_subset : rows ⊆ P := by
  intro z hz
  exact ⟨hz.1.le,hz.2.le,Or.inl hz.1⟩

theorem compact_preimage {K : Set Z} (hk : IsCompact K) (hs : K ⊆ P) :
    IsCompact ((Subtype.val : X → Z) ⁻¹' K) := by
  apply Subtype.isCompact_iff.mpr
  have he : (Subtype.val : X → Z) '' ((Subtype.val : X → Z) ⁻¹' K) = K := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z,hs hz⟩,hz,rfl⟩
  rwa [he]

theorem image_A : (Subtype.val : X → Z) '' A = rows := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z,rows_subset hz⟩,hz,rfl⟩

theorem limit_mem_closure (a : O) (ha : Ordinal.IsLimit a) : a ∈ closure (Iio a) := by
  by_contra hn
  have ho : IsOpen ((closure (Iio a))ᶜ) := isClosed_closure.isOpen_compl
  obtain ⟨b,hb,hsub⟩ := Ordinal.isOpen_iff.mp ho a hn ha
  have hs : Order.succ b ∈ Ioo b a := ⟨lt_succ b,ha.succ_lt hb⟩
  exact (hsub hs) (subset_closure hs.2)

theorem corner_closure : corner ∈ closure A := by
  apply closure_subtype.mpr
  rw [image_A,rows,closure_prod_eq]
  exact ⟨limit_mem_closure p p_limit,limit_mem_closure q Ordinal.isLimit_omega0⟩

theorem countable_bound (B : Set O) (hc : B.Countable) (hb : B ⊆ Iio p) :
    ∃ b : O, b<p ∧ B ⊆ Iic b := by
  by_cases hne : B.Nonempty
  · obtain ⟨f,hf⟩ := hc.exists_eq_range hne
    have hlt (n : ℕ) : f n < p := hb (hf.symm ▸ mem_range_self n)
    refine ⟨iSup f,Ordinal.iSup_sequence_lt_omega1 f hlt,?_⟩
    intro x hx
    rw [hf] at hx
    obtain ⟨n,rfl⟩ := hx
    exact Ordinal.le_iSup f n
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨0,p_limit.pos,empty_subset _⟩

theorem compact_bound (B : Set O) (hc : IsCompact B) (hb : B ⊆ Iio p) :
    ∃ b : O, b<p ∧ B ⊆ Iic b := by
  by_cases hne : B.Nonempty
  · obtain ⟨b,hb'⟩ := hc.exists_isGreatest hne
    exact ⟨b,hb hb'.1,hb'.2⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨0,p_limit.pos,empty_subset _⟩

theorem omega_bounded : CompactApprox.OmegaBounded X := by
  intro B hc
  let D : Set Z := (Subtype.val : X → Z) '' B
  let E : Set O := Prod.fst '' (D ∩ rows)
  have hE : E.Countable := ((hc.image (Subtype.val : X → Z)).mono inter_subset_left).image Prod.fst
  have hsub : E ⊆ Iio p := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2.1
  obtain ⟨b,hbp,hb⟩ := countable_bound E hE hsub
  let K := strip b ∪ topRow
  have hK : IsCompact K := (compact_strip b).union compact_topRow
  have hKP : K ⊆ P := union_subset (strip_subset b hbp) topRow_subset
  have hB : B ⊆ (Subtype.val : X → Z) ⁻¹' K := by
    intro x hx
    have hxP := x.property
    by_cases hq : x.val.2=q
    · exact Or.inr ⟨hxP.1,hq⟩
    · have hrow : x.val ∈ rows := ⟨hxP.2.2.resolve_right hq,lt_of_le_of_ne hxP.2.1 hq⟩
      exact Or.inl ⟨hb ⟨x.val,⟨⟨x,hx,rfl⟩,hrow⟩,rfl⟩,hxP.2.1⟩
  have hk := compact_preimage hK hKP
  exact hk.of_isClosed_subset isClosed_closure (closure_minimal hB hk.isClosed)

theorem compact_rows_bounded (K : Set Z) (hK : IsCompact K) (hs : K ⊆ P) :
    ∃ b : O, b<p ∧ K ∩ rows ⊆ strip b := by
  classical
  let E (n : ℕ) : Set O := Prod.fst '' (K ∩ Prod.snd ⁻¹' {(n : O)})
  have hE (n : ℕ) : IsCompact (E n) :=
    (hK.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst
  have hlt (n : ℕ) : E n ⊆ Iio p := by
    rintro _ ⟨z,hz,rfl⟩
    have hq : z.2=(n : O) := hz.2
    exact (hs hz.1).2.2.resolve_right (fun he => (Ordinal.nat_lt_omega0 n).ne (hq.symm.trans he))
  choose b hb hEb using fun n => compact_bound (E n) (hE n) (hlt n)
  refine ⟨iSup b,Ordinal.iSup_sequence_lt_omega1 b hb,?_⟩
  intro z hz
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp hz.2.2
  have hq : z.2 < q := hz.2.2
  exact ⟨(hEb n ⟨z,⟨hz.1,hn⟩,rfl⟩).trans (Ordinal.le_iSup b n),hq.le⟩

theorem corner_not_step : corner ∉ CompactApprox.Step A := by
  rintro ⟨B,hBA,hBc,hpB⟩
  let K : Set Z := (Subtype.val : X → Z) '' closure B
  have hk : IsCompact K := hBc.image continuous_subtype_val
  have hs : K ⊆ P := by rintro _ ⟨x,_,rfl⟩; exact x.property
  obtain ⟨b,hbp,hb⟩ := compact_rows_bounded K hk hs
  have hsub : (Subtype.val : X → Z) '' B ⊆ strip b := by
    rintro _ ⟨x,hx,rfl⟩
    exact hb ⟨⟨x,subset_closure hx,rfl⟩,hBA hx⟩
  have hp := closure_subtype.mp hpB
  have hc := closure_minimal hsub (isClosed_Iic.prod isClosed_Iic) hp
  exact (not_le_of_gt hbp) hc.1

theorem not_AC : ¬ CompactApprox.AC X :=
  fun h => corner_not_step (h A corner_closure)

/-- Transfer the compact tests to the ambient product. -/
theorem ambient_test (B : Set X)
    (h : ∀ K : Set X, IsCompact K → closure (B ∩ K) ⊆ B)
    (K : Set Z) (hk : IsCompact K) (hs : K ⊆ P) :
    closure (((Subtype.val : X → Z) '' B) ∩ K) ⊆ (Subtype.val : X → Z) '' B := by
  let L := (Subtype.val : X → Z) ⁻¹' K
  have hL := compact_preimage hk hs
  have he : (Subtype.val : X → Z) '' (B ∩ L) = ((Subtype.val : X → Z) '' B) ∩ K := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,hx.2⟩
    · rintro ⟨⟨x,hx,rfl⟩,hxK⟩
      exact ⟨x,⟨hx,hxK⟩,rfl⟩
  intro z hz
  have hzK := closure_minimal inter_subset_right hk.isClosed hz
  let x : X := ⟨z,hs hzK⟩
  have hx : x ∈ closure (B ∩ L) := closure_subtype.mpr (he.symm ▸ hz)
  exact ⟨x,h L hL hx,rfl⟩

theorem weak_AC : CompactApprox.WeakAC X := by
  classical
  apply CompactApprox.weakAC_iff_compact_closed_tests.mpr
  intro B hB
  let D : Set Z := (Subtype.val : X → Z) '' B
  apply closure_subset_iff_isClosed.mp
  intro x hx
  have hxD : x.val ∈ closure D := closure_subtype.mp hx
  have hxP := x.property
  have htest (K : Set Z) (hk : IsCompact K) (hs : K ⊆ P) :
      closure (D ∩ K) ⊆ D := ambient_test B hB K hk hs
  have hmem : x.val ∈ D := by
    by_cases hlt : x.val.1 < p
    · have hK := htest (strip x.val.1) (compact_strip _) (strip_subset _ hlt)
      apply hK
      apply mem_closure_iff.mpr
      intro U hU hxU
      let V : Set Z := U ∩ Prod.fst ⁻¹' Iio (Order.succ x.val.1)
      have hV : IsOpen V := hU.inter (isOpen_Iio.preimage continuous_fst)
      have hxV : x.val ∈ V := by
        refine ⟨hxU,?_⟩
        change x.val.1 < Order.succ x.val.1
        exact Order.lt_succ _
      obtain ⟨z,hzV,hzD⟩ := mem_closure_iff.mp hxD V hV hxV
      obtain ⟨y,hy,rfl⟩ := hzD
      have hyl : y.val.1 < Order.succ x.val.1 := hzV.2
      exact ⟨y.val,hzV.1,⟨⟨y,hy,rfl⟩,⟨Order.lt_succ_iff.mp hyl,y.property.2.1⟩⟩⟩
    · have he : x.val.1=p := le_antisymm hxP.1 (le_of_not_gt hlt)
      have hq : x.val.2=q := hxP.2.2.resolve_left hlt
      apply Classical.byContradiction
      intro hnot
      have htop : IsClosed (D ∩ topRow) := by
        apply closure_subset_iff_isClosed.mp
        intro z hz
        exact ⟨htest topRow compact_topRow topRow_subset hz,
          closure_minimal inter_subset_right compact_topRow.isClosed hz⟩
      let E : Set O := Prod.fst '' (D ∩ topRow)
      have hE : IsCompact E :=
        (compact_topRow.of_isClosed_subset htop inter_subset_right).image continuous_fst
      have hltE : E ⊆ Iio p := by
        rintro _ ⟨z,hz,rfl⟩
        have hle : z.1≤p := hz.2.1
        refine lt_of_le_of_ne hle ?_
        intro hz1
        have hz2 : z.2=q := hz.2.2
        have hzEq : z=x.val := Prod.ext (hz1.trans he.symm) (hz2.trans hq.symm)
        apply hnot
        rw [← hzEq]
        exact hz.1
      obtain ⟨a,hap,ha⟩ := compact_bound E hE hltE
      have hchoose (n : ℕ) : ∃ z : Z, z ∈ D ∧ a < z.1 ∧ (n : O) < z.2 := by
        let V : Set Z := Ioi a ×ˢ Ioi (n : O)
        have hV : IsOpen V := isOpen_Ioi.prod isOpen_Ioi
        have hxV : x.val ∈ V := ⟨by simpa [he] using hap,by simpa [hq] using Ordinal.nat_lt_omega0 n⟩
        obtain ⟨z,hzV,hzD⟩ := mem_closure_iff.mp hxD V hV hxV
        exact ⟨z,hzD,hzV.1,hzV.2⟩
      choose z hzD hza hzn using hchoose
      have hzP (n : ℕ) : z n ∈ P := by
        obtain ⟨y,_,hy⟩ := hzD n
        rw [← hy]
        exact y.property
      have hzlt (n : ℕ) : (z n).1<p := by
        apply (hzP n).2.2.resolve_right
        intro hh
        exact (not_le_of_gt (hza n)) (ha ⟨z n,⟨hzD n,⟨(hzP n).1,hh⟩⟩,rfl⟩)
      let b := iSup (fun n => (z n).1)
      have hbp : b<p := Ordinal.iSup_sequence_lt_omega1 _ hzlt
      let K : Set Z := Icc (Order.succ a) b ×ˢ Iic q
      have hK : IsCompact K := isCompact_Icc.prod (compact_Iic_O q)
      have hKP : K ⊆ P := by
        intro y hy
        exact ⟨hy.1.2.trans hbp.le,hy.2,Or.inl (hy.1.2.trans_lt hbp)⟩
      have hzK (n : ℕ) : z n ∈ K :=
        ⟨⟨succ_le_of_lt (hza n),Ordinal.le_iSup _ n⟩,(hzP n).2.1⟩
      let F := closure (range z)
      have hFK : F ⊆ K := closure_minimal (by rintro _ ⟨n,rfl⟩; exact hzK n) hK.isClosed
      have hF : IsCompact F := hK.of_isClosed_subset isClosed_closure hFK
      let G : Set O := Prod.snd '' F
      have hG : IsCompact G := hF.image continuous_snd
      have hGne : G.Nonempty := ⟨(z 0).2,z 0,subset_closure (mem_range_self 0),rfl⟩
      obtain ⟨m,hm⟩ := hG.exists_isGreatest hGne
      have hmq : m ≤ q := by
        obtain ⟨y,hy,rfl⟩ := hm.1
        exact (hFK hy).2
      have hqm : q ≤ m := by
        apply Ordinal.omega0_le.mpr
        intro n
        exact (hzn n).le.trans (hm.2 ⟨z n,subset_closure (mem_range_self n),rfl⟩)
      obtain ⟨y,hy,hyq⟩ := hm.1
      have hyq' : y.2=q := hyq.trans (le_antisymm hmq hqm)
      have hRD : range z ⊆ D ∩ K := by
        rintro _ ⟨n,rfl⟩
        exact ⟨hzD n,hzK n⟩
      have hyD : y ∈ D := htest K hK hKP (closure_mono hRD hy)
      have hya : y.1≤a := ha ⟨y,⟨hyD,⟨(hKP (hFK hy)).1,hyq'⟩⟩,rfl⟩
      exact (not_le_of_gt (lt_succ a)) ((hFK hy).1.1.trans hya)
  obtain ⟨y,hy,hyx⟩ := hmem
  exact (Subtype.ext hyx) ▸ hy

theorem P1012_candidate : CompactApprox.OmegaBounded X ∧
    CompactApprox.WeakAC X ∧ ¬ CompactApprox.AC X :=
  ⟨omega_bounded,weak_AC,not_AC⟩


/-- Explicit countable-open-cover formulation; omega-boundedness suffices. -/
theorem countable_cover_finite {Y : Type*} [TopologicalSpace Y]
    (hb : CompactApprox.OmegaBounded Y) (U : ℕ → Set Y)
    (ho : ∀ n, IsOpen (U n)) (hu : (⋃ n, U n) = Set.univ) :
    ∃ F : Finset ℕ, (⋃ n ∈ F, U n) = Set.univ := by
  classical
  by_contra hn
  have hw (n : ℕ) : ∃ y : Y, ∀ k ≤ n, y ∉ U k := by
    have hne : (⋃ k ∈ Finset.range (n+1), U k) ≠ Set.univ :=
      fun h => hn ⟨Finset.range (n+1),h⟩
    have he : ¬ (Set.univ : Set Y) ⊆ ⋃ k ∈ Finset.range (n+1), U k := by
      intro h
      exact hne (Set.Subset.antisymm (Set.subset_univ _) h)
    obtain ⟨y,_,hy⟩ := Set.not_subset.mp he
    refine ⟨y,?_⟩
    intro k hk hyk
    exact hy (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),hyk⟩⟩)
  choose y hy using hw
  have hK : IsCompact (closure (Set.range y)) := hb _ (Set.countable_range y)
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U ho (by rw [hu]; exact Set.subset_univ _)
  let N := F.sup id
  have hmem := hF (subset_closure (Set.mem_range_self N))
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨hkF,hyk⟩ := Set.mem_iUnion.mp hk
  exact hy N k (Finset.le_sup (f := id) hkF) hyk

theorem P1012_countably_compact_candidate :
    (∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n) = Set.univ →
      ∃ F : Finset ℕ, (⋃ n ∈ F, U n) = Set.univ) ∧
    CompactApprox.WeakAC X ∧ ¬ CompactApprox.AC X :=
  ⟨countable_cover_finite omega_bounded,weak_AC,not_AC⟩


/-- Away from the deleted edge, compact vertical sections supply the
first-step witnesses. At the corner itself there is no such witness. -/
theorem noncorner_step (x : X) (hx : x ≠ corner) : x ∈ CompactApprox.Step A := by
  have hlt : x.val.1 < p := by
    apply Classical.byContradiction
    intro hn
    have he : x.val.1=p := le_antisymm x.property.1 (le_of_not_gt hn)
    have hq : x.val.2=q := x.property.2.2.resolve_left hn
    exact hx (Subtype.ext (Prod.ext he hq))
  by_cases hq : x.val.2=q
  · let K := (Subtype.val : X → Z) ⁻¹' strip x.val.1
    have hK := compact_preimage (compact_strip x.val.1) (strip_subset _ hlt)
    apply (CompactApprox.step_compact_tests A x).mpr
    refine ⟨K,hK,closure_subtype.mpr ?_⟩
    let V : Set Z := {x.val.1} ×ˢ Iio q
    have hV : V ⊆ (Subtype.val : X → Z) '' (A ∩ K) := by
      intro z hz
      have hz1 : z.1=x.val.1 := hz.1
      have hz2 : z.2<q := hz.2
      have hr : z ∈ rows := ⟨by rw [hz1]; exact hlt,hz2⟩
      refine ⟨⟨z,rows_subset hr⟩,⟨hr,?_⟩,rfl⟩
      change z ∈ strip x.val.1
      exact ⟨hz1.le,hz2.le⟩
    apply closure_mono hV
    change x.val ∈ closure ({x.val.1} ×ˢ Iio q)
    rw [closure_prod_eq]
    refine ⟨subset_closure (mem_singleton _),?_⟩
    rw [hq]
    exact limit_mem_closure q Ordinal.isLimit_omega0
  · apply CompactApprox.subset_step A
    exact ⟨hlt,lt_of_le_of_ne x.property.2.1 hq⟩

theorem corner_second_step : corner ∈ CompactApprox.Step (CompactApprox.Step A) := by
  let K := (Subtype.val : X → Z) ⁻¹' topRow
  have hK := compact_preimage compact_topRow topRow_subset
  apply (CompactApprox.step_compact_tests (CompactApprox.Step A) corner).mpr
  refine ⟨K,hK,closure_subtype.mpr ?_⟩
  let V : Set Z := Iio p ×ˢ {q}
  have hV : V ⊆ (Subtype.val : X → Z) '' (CompactApprox.Step A ∩ K) := by
    intro z hz
    have hz1 : z.1<p := hz.1
    have hz2 : z.2=q := hz.2
    have hzT : z ∈ topRow := ⟨hz1.le,hz2⟩
    let y : X := ⟨z,topRow_subset hzT⟩
    have hy : y ≠ corner := by
      intro he
      exact hz1.ne (congrArg (fun t : X => t.val.1) he)
    exact ⟨y,⟨noncorner_step y hy,hzT⟩,rfl⟩
  apply closure_mono hV
  change (p,q) ∈ closure (Iio p ×ˢ {q})
  rw [closure_prod_eq]
  exact ⟨limit_mem_closure p p_limit,subset_closure (mem_singleton _)⟩

theorem exact_two_steps : CompactApprox.Step A = {corner}ᶜ ∧
    CompactApprox.Step (CompactApprox.Step A) = Set.univ := by
  constructor
  · ext x
    constructor
    · intro hx
      intro he
      have he' : x=corner := he
      subst x
      exact corner_not_step hx
    · intro hx
      exact noncorner_step x hx
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    by_cases hx : x=corner
    · simpa only [hx] using corner_second_step
    · exact CompactApprox.subset_step _ (noncorner_step x hx)

#print axioms exact_two_steps

#print axioms P1012_countably_compact_candidate

#print axioms omega_bounded
#print axioms not_AC
#print axioms weak_AC
#print axioms P1012_candidate
end
end OrdinalPlank


namespace RankedRules
open Set
set_option autoImplicit false
set_option warningAsError true
universe u
abbrev Rule (A : Type u) := Set A → A → Prop
variable {A : Type u}

def Step (R : Rule A) (D : Set A) : Set A :=
  {x | ∃ B : Set A, B ⊆ D ∧ R B x}

def Stable (R : Rule A) (D : Set A) : Prop := Step R D ⊆ D

def Hull (R : Rule A) (D : Set A) : Set A :=
  {x | ∀ E : Set A, D⊆E → Stable R E → x∈E}

theorem hull_contains (R : Rule A) (D : Set A) : D ⊆ Hull R D := by
  intro x hx E hE _
  exact hE hx

theorem hull_stable (R : Rule A) (D : Set A) : Stable R (Hull R D) := by
  rintro x ⟨B,hB,hR⟩ E hE hs
  exact hs ⟨B,fun y hy => hB hy E hE hs,hR⟩

def ValidBudget (R : Rule A) (W : A → Ordinal.{0} → Prop) : Prop :=
  ∀ x p, W x p → ∃ B : Set A, R B x ∧
    ∀ y∈B, ∃ q : Ordinal.{0}, q<p ∧ W y q

def Budget (R : Rule A) (x : A) (p : Ordinal.{0}) : Prop :=
  ∃ W : A → Ordinal.{0} → Prop, W x p ∧ ValidBudget R W

theorem budget_sound (R : Rule A) (x : A) (p : Ordinal.{0})
    (h : Budget R x p) : x ∈ Hull R ∅ := by
  obtain ⟨W,hW,hstep⟩ := h
  have hwf : WellFounded (fun x y : Ordinal.{0} => x < y) := wellFounded_lt
  induction p using hwf.induction generalizing x with
  | h p ih =>
    obtain ⟨B,hB,hq⟩ := hstep x p hW
    apply hull_stable R ∅
    refine ⟨B,?_,hB⟩
    intro y hy
    obtain ⟨q,hqp,hWy⟩ := hq y hy
    exact ih q hqp y hWy

def EdgeRule (r : A → A → Prop) : Rule A :=
  fun B x => B = {y | r y x}

/-- The universal-child instance is precisely the accessibility rank. -/
theorem edge_budget_iff_acc {A : Type} (r : A → A → Prop) (x : A) (p : Ordinal.{0}) :
    Budget (EdgeRule r) x p ↔ ∃ h : Acc r x, h.rank ≤ p := by
  constructor
  · rintro ⟨W,hW,hs⟩
    apply P1004.acc_rank_budget W _ p x hW
    intro a q ha b hb
    obtain ⟨B,hB,hstep⟩ := hs a q ha
    apply hstep b
    change B = {y | r y a} at hB
    rw [hB]
    exact hb
  · intro h
    let W (a : A) (q : Ordinal.{0}) := ∃ h : Acc r a, h.rank ≤ q
    refine ⟨W,h,?_⟩
    intro a q ha
    obtain ⟨h,hq⟩ := ha
    refine ⟨{y | r y a},rfl,?_⟩
    intro y hy
    let hy' := h.inv hy
    exact ⟨hy'.rank,(Acc.rank_lt_of_rel h hy).trans_le hq,hy',le_rfl⟩

theorem radul_budget_iff (X : Type) [MetricSpace X] (s : Finset ℕ) (p : Ordinal.{0}) :
    Budget (EdgeRule (P1004.Edge X)) s p ↔ P1004.RadulLE X s p := by
  rw [edge_budget_iff_acc]
  constructor
  · rintro ⟨h,hp⟩
    exact P1004.radul_of_acc X h p hp
  · exact P1004.acc_of_radul X

/-- The P1004 product argument with the rule-budget interface in place
of the direct accessibility-budget call. -/
theorem product_by_rules {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (hX : Acc (P1004.Edge X) (∅ : Finset ℕ))
    (hY : Acc (P1004.Edge Y) (∅ : Finset ℕ)) :
    ∃ hP : Acc (P1004.Edge (X × Y)) (∅ : Finset ℕ),
      hP.rank ≤ (hY.rank+1)*hX.rank+hY.rank := by
  let wx := P1004.wf_of_root X hX
  let wy := P1004.wf_of_root Y hY
  let W : Finset ℕ → Ordinal.{0} → Prop := fun s p =>
    ∃ st : P1004.BlockState Y s,
      p = P1004.potential (P1004.rank wy ∅) (P1004.rank wx st.e) (P1004.rank wy st.u)
  have hs : ValidBudget (EdgeRule (P1004.MaxEdge (X × Y))) W := by
    intro s p hp
    obtain ⟨st,rfl⟩ := hp
    refine ⟨{t | P1004.MaxEdge (X × Y) t s},rfl,?_⟩
    intro t ht
    obtain ⟨st',hs⟩ := P1004.blockState_step wx wy st ht
    refine ⟨P1004.potential (P1004.rank wy ∅) (P1004.rank wx st'.e)
      (P1004.rank wy st'.u),?_,⟨st',rfl⟩⟩
    exact P1004.ordinal_descent (P1004.rank wy ∅) hs
  have hi : W ∅ ((hY.rank+1)*hX.rank+hY.rank) :=
    ⟨P1004.emptyState Y,rfl⟩
  obtain ⟨hm,hle⟩ := (edge_budget_iff_acc _ _ _).mp ⟨W,hi,hs⟩
  obtain ⟨hp,hpm⟩ := P1004.full_rank_le_max_rank (X × Y) hm
  exact ⟨hp,hpm.trans hle⟩

section Compact
variable {X : Type u} [TopologicalSpace X]

def CompactRule : Rule X := fun B x => IsCompact (closure B) ∧ x∈closure B

theorem step_exact (D : Set X) : Step CompactRule D = CompactApprox.Step D := rfl

theorem weakAC_iff_ruleHull :
    CompactApprox.WeakAC X ↔ ∀ D : Set X, Hull CompactRule D = closure D := by
  constructor
  · intro h D
    apply Subset.antisymm
    · intro x hx
      apply hx (closure D) subset_closure
      rintro y ⟨B,hB,_,hy⟩
      exact closure_minimal hB isClosed_closure hy
    · have hc : IsClosed (Hull CompactRule D) :=
        CompactApprox.closed_of_step_subset h _ (hull_stable CompactRule D)
      exact closure_minimal (hull_contains CompactRule D) hc
  · intro h D hn
    by_contra! hnot
    have hs : Stable CompactRule D := by
      intro x hx
      by_contra hxD
      exact hnot x hx hxD
    have he : Hull CompactRule D ⊆ D := fun x hx => hx D Subset.rfl hs
    rw [h D] at he
    exact hn (closure_subset_iff_isClosed.mp he)

def SeedRule (D : Set X) : Rule X :=
  fun B x => (B=∅ ∧ x∈D) ∨ CompactRule B x

theorem budget_zero_mem {D : Set X} {W : X → Ordinal.{0} → Prop}
    (hs : ValidBudget (SeedRule D) W) {x : X} (hx : W x 0) : x∈D := by
  obtain ⟨B,hB,hq⟩ := hs x 0 hx
  rcases hB with hB | hB
  · exact hB.2
  · have he : B=∅ := by
      apply Subset.antisymm _ (empty_subset _)
      intro y hy
      obtain ⟨q,hq',_⟩ := hq y hy
      exact False.elim ((not_lt_of_ge (Ordinal.zero_le q)) hq')
    have hh := hB.2
    rw [he,closure_empty] at hh
    exact False.elim hh

theorem budget_one_step [T1Space X] (D : Set X) (x : X)
    (h : Budget (SeedRule D) x 1) : x∈CompactApprox.Step D := by
  obtain ⟨W,hW,hs⟩ := h
  obtain ⟨B,hB,hq⟩ := hs x 1 hW
  rcases hB with hB | hB
  · exact CompactApprox.subset_step D hB.2
  · refine ⟨B,?_,hB.1,hB.2⟩
    intro y hy
    obtain ⟨q,hq',hyW⟩ := hq y hy
    rw [Ordinal.lt_one_iff_zero.mp hq'] at hyW
    exact budget_zero_mem hs hyW

theorem two_step_budget (D : Set X) (x : X)
    (h : x∈CompactApprox.Step (CompactApprox.Step D)) :
    Budget (SeedRule D) x 2 := by
  let W (y : X) (p : Ordinal.{0}) :=
    (p=0 ∧ y∈D) ∨ (p=1 ∧ y∈CompactApprox.Step D) ∨
      (p=2 ∧ y∈CompactApprox.Step (CompactApprox.Step D))
  refine ⟨W,Or.inr (Or.inr ⟨rfl,h⟩),?_⟩
  intro y p hp
  rcases hp with ⟨rfl,hy⟩ | ⟨rfl,hy⟩ | ⟨rfl,hy⟩
  · refine ⟨∅,Or.inl ⟨rfl,hy⟩,?_⟩
    intro z hz
    exact False.elim hz
  · obtain ⟨B,hB,hK,hcl⟩ := hy
    refine ⟨B,Or.inr ⟨hK,hcl⟩,?_⟩
    intro z hz
    exact ⟨0,zero_lt_one,Or.inl ⟨rfl,hB hz⟩⟩
  · obtain ⟨B,hB,hK,hcl⟩ := hy
    refine ⟨B,Or.inr ⟨hK,hcl⟩,?_⟩
    intro z hz
    exact ⟨1,by norm_num,Or.inr (Or.inl ⟨rfl,hB hz⟩)⟩

end Compact

/-- A concrete rank-two compact inference obstruction, using the same
budget predicate as the transfinite product proof. -/
theorem plank_budget_two_not_one :
    Budget (SeedRule OrdinalPlank.A) OrdinalPlank.corner 2 ∧
      ¬ Budget (SeedRule OrdinalPlank.A) OrdinalPlank.corner 1 := by
  exact ⟨two_step_budget _ _ OrdinalPlank.corner_second_step,
    fun h => OrdinalPlank.corner_not_step (budget_one_step _ _ h)⟩

#print axioms budget_sound
#print axioms radul_budget_iff
#print axioms product_by_rules
#print axioms weakAC_iff_ruleHull
#print axioms plank_budget_two_not_one
end RankedRules
