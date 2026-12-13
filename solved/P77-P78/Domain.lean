import Detector
import P53RectangularClosure

open Set TopologicalSpace FunctionCertificates FunctionCertificates.Concordance
namespace DomainTest
universe u
variable {Y S T : Type u} [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace T]

def AllConcordant (A : Type u) [TopologicalSpace A] : Prop :=
  ∀ (B : Type u) [TopologicalSpace B], Concordant A B

def AllHarmonic (A : Type u) [TopologicalSpace A] : Prop :=
  ∀ (B : Type u) [TopologicalSpace B], P68.HarmonicFor A B

theorem pullDiagonal {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    (L : P → X) (hL : Continuous L) (V : Set X) (hv : IsOpen V) :
    IsOpen (L ⁻¹' V) := by
  exact hL.isOpen_preimage V hv

theorem readConstant {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (p : B) (V : Set (A × B)) (hv : IsOpen V) :
    IsOpen ((fun y : A => (y,p)) ⁻¹' V) := by
  exact (Continuous.prodMk_left p).isOpen_preimage V hv

theorem moving (a : Y) (D : Set S) (hd : IsOpen D) :
    @IsOpen _ (splitTopology Y (Y × S))
      {g : C(Y,Y × S) | (g (g a).1).2 ∈ D} := by
  intro P _ g hg
  let F : P × Y → Y × S := fun z => g z.1 z.2
  have hf : Continuous F := hg
  have hm : Continuous (fun p : P => (p,(F (p,a)).1)) :=
    continuous_id.prodMk (hf.comp (continuous_id.prodMk (continuous_const (y := a)))).fst
  exact hd.preimage (hf.comp hm).snd

variable (p q : S) (hs : ∀ V : Set S, IsOpen V → q ∈ V → p ∈ V)
    (W : Set T) (hw : IsOpen W)

noncomputable def code (hs : ∀ V : Set S, IsOpen V → q ∈ V → p ∈ V)
    (hw : IsOpen W) (z : C(Y,T) × Y) : C(Y,Y × S) :=
  ⟨fun x => (z.2, indicator p q (z.1 ⁻¹' W) x),
   continuous_const.prodMk (indicator_cont p q hs _ (hw.preimage z.1.continuous))⟩

theorem codeContinuous :
    @Continuous (C(Y,T) × Y) C(Y,Y × S)
      (@instTopologicalSpaceProd _ _ (isTopology Y T) inferInstance)
      (isTopology Y (Y × S)) (code p q W hs hw) := by
  classical
  letI : TopologicalSpace C(Y,T) := isTopology Y T
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨H,V,hH,hV,rfl⟩
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨f,y⟩ (h : code p q W hs hw (f,y) ⁻¹' V ∈ H)
  have htop := hH.2.1 _ h univ isOpen_univ (subset_univ _)
  by_cases hq : (y,q) ∈ V
  · refine ⟨univ ×ˢ ((fun x : Y => (x,q)) ⁻¹' V),?_,
      isOpen_univ.prod (readConstant q V hV),trivial,hq⟩
    rintro ⟨g,x⟩ ⟨_,hx⟩
    change (x,q) ∈ V at hx
    have hp : (x,p) ∈ V := hs _ (hV.preimage (continuous_const.prodMk continuous_id)) hx
    apply hH.2.1 _ htop _ (hV.preimage (code p q W hs hw (g,x)).continuous)
    intro a _
    change (x,indicator p q (g ⁻¹' W) a) ∈ V
    by_cases ha : g a ∈ W <;> simp [FunctionCertificates.indicator,ha,hx,hp]
  by_cases hp : (y,p) ∈ V
  · have htest : IsOpen (isTest H W : Set C(Y,T)) :=
      isOpen_generateFrom_of_mem ⟨H,W,hH,hw,rfl⟩
    have hmem : f ⁻¹' W ∈ H := by
      apply hH.2.1 _ h _ (hw.preimage f.continuous)
      intro x hx
      change (y,indicator p q (f ⁻¹' W) x) ∈ V at hx
      change f x ∈ W
      by_contra he
      exact hq (by simpa [FunctionCertificates.indicator,he] using hx)
    refine ⟨isTest H W ×ˢ ((fun x : Y => (x,p)) ⁻¹' V),?_,
      htest.prod (readConstant p V hV),hmem,hp⟩
    rintro ⟨g,x⟩ ⟨hg,hx⟩
    apply hH.2.1 (g ⁻¹' W) hg _ (hV.preimage (code p q W hs hw (g,x)).continuous)
    intro a ha
    change (x,indicator p q (g ⁻¹' W) a) ∈ V
    change (x,p) ∈ V at hx
    change g a ∈ W at ha
    simpa [FunctionCertificates.indicator,ha] using hx
  · have hem : ∅ ∈ H := by
      apply hH.2.1 _ h _ isOpen_empty
      intro x hx
      change (y,indicator p q (f ⁻¹' W) x) ∈ V at hx
      by_cases ha : f x ∈ W <;> simp [FunctionCertificates.indicator,ha,hp,hq] at hx
    refine ⟨univ,?_,isOpen_univ,trivial⟩
    intro z _
    exact hH.2.1 _ hem _ (hV.preimage (code p q W hs hw z).continuous) (empty_subset _)

theorem productForcesEvaluation (pair : SierpinskiPair S) (h : Concordant Y (Y × S)) :
    @Continuous (C(Y,T) × Y) T (@instTopologicalSpaceProd _ _ (isTopology Y T) inferInstance)
      inferInstance (fun z => z.1 z.2) := by
  classical
  letI : TopologicalSpace C(Y,T) := isTopology Y T
  obtain ⟨a,b,hab,D,hd,ha,hb⟩ := pair
  apply continuous_def.mpr
  intro U hu
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  let E := {g : C(Y,Y × S) | (g (g z.2).1).2 ∈ D}
  have he : @IsOpen _ (isTopology Y (Y × S)) E := by
    rw [show isTopology Y (Y × S) = splitTopology Y (Y × S) from h]
    exact moving z.2 D hd
  have eq : (fun r : C(Y,T) × Y => r.1 r.2) ⁻¹' U = code a b U hab hu ⁻¹' E := by
    ext r
    change r.1 r.2 ∈ U ↔ FunctionCertificates.indicator a b (r.1 ⁻¹' U) r.2 ∈ D
    by_cases hx : r.1 r.2 ∈ U <;> simp [FunctionCertificates.indicator,hx,ha,hb]
  refine ⟨_,Subset.rfl,?_,hz⟩
  rw [eq]
  letI : TopologicalSpace C(Y,Y × S) := isTopology Y (Y × S)
  exact pullDiagonal _ (codeContinuous a b hab U hu) _ he

theorem productConcordance (pair : SierpinskiPair S) :
    Concordant Y (Y × S) ↔ AllConcordant Y := by
  refine ⟨fun h B _ => ?_,fun h => h _⟩
  exact le_antisymm (split_le_conjoining _ (productForcesEvaluation pair h))
    (split_finest _ isbell_splitting)

theorem productHarmonicity (pair : SierpinskiPair S) :
    P68.HarmonicFor Y (Y × S) ↔ AllHarmonic Y := by
  refine ⟨fun h B _ => ?_,fun h => h _⟩
  have hc : Consonant Y := by
    intro H hH U hu
    by_cases he : U.Nonempty
    · obtain ⟨y,_⟩ := he
      obtain ⟨a,b,hab,D,hd,ha,hb⟩ := pair
      have hp : ∀ V : Set (Y × S), IsOpen V → (y,b) ∈ V → (y,a) ∈ V :=
        fun V hv => hab _ (hv.preimage (continuous_const.prodMk continuous_id))
      exact (sierpinski_topology_detector (y,a) (y,b) hp (Prod.snd ⁻¹' D)
        (hd.preimage continuous_snd) ha hb).mp h.1 H hH U hu
    · rw [not_nonempty_iff_eq_empty.mp he] at hu ⊢
      exact ⟨∅,isCompact_empty,Subset.rfl,hH.2.1 _ hu⟩
  exact ⟨consonance_all_targets hc, (productConcordance pair).mp h.2 B⟩

theorem coPost (k : C(S,T)) :
    @Continuous C(Y,S) C(Y,T) (coTopology Y S) (coTopology Y T) (post k) := by
  letI : TopologicalSpace C(Y,S) := coTopology Y S
  apply continuous_generateFrom_iff.mpr
  rintro V ⟨K,W',hk,hw',rfl⟩
  exact isOpen_generateFrom_of_mem ⟨K,k ⁻¹' W',hk,hw'.preimage k.continuous,rfl⟩

theorem harmonicRetract (i : C(S,T)) (r : C(T,S)) (hri : Function.LeftInverse r i)
    (ht : P68.HarmonicFor Y T) : P68.HarmonicFor Y S := by
  refine ⟨?_,concordance_retract i r hri ht.2⟩
  have hleft : Function.LeftInverse (post (X:=Y) r) (post i) := by
    intro f
    ext x
    exact hri (f x)
  rw [retract_induced_eq _ _ _ _ (coPost (Y:=Y) i) (coPost r) hleft,
    ht.1,is_retract_exact i r hri]

theorem P77_retract (pair : SierpinskiPair S) (i : C(Y × S,T)) (r : C(T,Y × S))
    (hri : Function.LeftInverse r i) : Concordant Y T ↔ AllConcordant Y :=
  ⟨fun h => (productConcordance pair).mp (concordance_retract i r hri h),fun h => h _⟩

theorem P78_retract (pair : SierpinskiPair S) (i : C(Y × S,T)) (r : C(T,Y × S))
    (hri : Function.LeftInverse r i) : P68.HarmonicFor Y T ↔ AllHarmonic Y :=
  ⟨fun h => (productHarmonicity pair).mp (harmonicRetract i r hri h),fun h => h _⟩

open DirectSplitting TestSpaceCertificates

theorem splitNatural (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] :
    splitTopology A B = Natural (Concrete A B) := by
  have he (t : TopologicalSpace C(A,B)) :
      Splitting t ↔ BookSplits A B univ t := by
    constructor
    · intro h s _ hj
      exact @h s.carrier s.topology s.label hj
    · intro h P inst g hg
      exact h ⟨P,inst,g⟩ trivial hg
  apply le_antisymm
  · apply split_finest
    rw [he,book_splits_iff,splits_greatest_iff]
    exact fun _ h => h
  · have hn := (he _).mp (split_is_splitting (X:=A) (Y:=B))
    rw [book_splits_iff,splits_greatest_iff] at hn
    exact hn

def obstruction (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
    (G : Set (Set C(A,B))) : Prop :=
  ∃ U : Set C(A,B), DirectOpen (Concrete A B) U ∧
    ∃ f ∈ U, ∀ L : List (Set C(A,B)), (∀ R ∈ L, R ∈ G ∧ f ∈ R) →
      ∃ g ∉ U, ∀ R ∈ L, g ∈ R

theorem finiteLocal {M : Type u} (G : Set (Set M)) (U : Set M) :
    @IsOpen _ (generateFrom G) U ↔
    ∀ f ∈ U, ∃ L : List (Set M), (∀ R ∈ L, R ∈ G ∧ f ∈ R) ∧
      ∀ g, (∀ R ∈ L, g ∈ R) → g ∈ U := by
  classical
  constructor
  · intro hu
    change GenerateOpen G U at hu
    induction hu with
    | basic s hs =>
      intro f hf
      exact ⟨[s],by simpa using And.intro hs hf,fun _ h => h _ (by simp)⟩
    | univ => exact fun _ _ => ⟨[],by simp,fun _ _ => trivial⟩
    | inter s t _ _ h1 h2 =>
      intro f hf
      obtain ⟨L,hL,h⟩ := h1 f hf.1
      obtain ⟨N,hN,k⟩ := h2 f hf.2
      refine ⟨L ++ N,fun R hR => (List.mem_append.mp hR).elim (hL R) (hN R),fun g hg => ?_⟩
      exact ⟨h g fun R hr => hg R (List.mem_append.mpr (.inl hr)),
        k g fun R hr => hg R (List.mem_append.mpr (.inr hr))⟩
    | sUnion S' _ ih =>
      intro f hf
      obtain ⟨s,hs,hfs⟩ := mem_sUnion.mp hf
      obtain ⟨L,hL,h⟩ := ih s hs f hfs
      exact ⟨L,hL,fun g hg => mem_sUnion.mpr ⟨s,hs,h g hg⟩⟩
  · letI := generateFrom G
    intro h
    apply isOpen_iff_forall_mem_open.mpr
    intro f hf
    obtain ⟨L,hL,hl⟩ := h f hf
    refine ⟨⋂ R ∈ L.toFinset, R,fun g hg => hl g fun R hr =>
      mem_iInter₂.mp hg _ (List.mem_toFinset.mpr hr),?_,
      mem_iInter₂.mpr fun R hr => (hL R (List.mem_toFinset.mp hr)).2⟩
    exact L.toFinset.finite_toSet.isOpen_biInter (fun R hr =>
      isOpen_generateFrom_of_mem (hL R (List.mem_toFinset.mp hr)).1)

theorem obstruction_iff (G : Set (Set C(Y,T))) (hspl : splitTopology Y T ≤ generateFrom G) :
    obstruction Y T G ↔ generateFrom G ≠ splitTopology Y T := by
  classical
  constructor
  · rintro ⟨U,hu,f,hf,hbad⟩ he
    have ho : @IsOpen _ (generateFrom G) U := by
      rw [he,splitNatural]
      exact (P53_book Y T U).mpr hu
    obtain ⟨L,hL,h⟩ := (finiteLocal G U).mp ho f hf
    obtain ⟨g,hg,hg'⟩ := hbad L hL
    exact hg (h g hg')
  · intro hn
    by_contra h
    apply hn
    refine le_antisymm ?_ hspl
    intro U hu
    rw [splitNatural] at hu
    apply (finiteLocal G U).mpr
    intro f hf
    by_contra! hbad
    apply h
    refine ⟨U,(P53_book Y T U).mp hu,f,hf,fun L hL => ?_⟩
    obtain ⟨g,hg,hg'⟩ := hbad L hL
    exact ⟨g,hg',hg⟩

theorem isFailure : obstruction Y T (isSubbase Y T) ↔ ¬ Concordant Y T :=
  obstruction_iff _ (split_finest _ isbell_splitting)

theorem coFailure : obstruction Y T (coSubbase Y T) ↔ ¬ P68.HarmonicFor Y T := by
  have h1 : splitTopology Y T ≤ isTopology Y T := split_finest _ isbell_splitting
  have h2 : isTopology Y T ≤ coTopology Y T := is_finer_co
  rw [obstruction_iff _ (h1.trans h2)]
  exact not_congr ⟨fun h => ⟨le_antisymm (le_trans (le_of_eq h) h1) h2,
    le_antisymm (le_trans h2 (le_of_eq h)) h1⟩,fun h => h.1.trans h.2⟩

/-- A concrete two-point target in the same universe as the domain. -/
def Bit := ULift.{u} Bool

instance : TopologicalSpace Bit.{u} where
  IsOpen V := (⟨false⟩ : ULift.{u} Bool) ∈ V → (⟨true⟩ : ULift.{u} Bool) ∈ V
  isOpen_univ _ := trivial
  isOpen_inter _ _ hs' ht h := ⟨hs' h.1,ht h.2⟩
  isOpen_sUnion _ h hm := by
    obtain ⟨V,hv,h'⟩ := mem_sUnion.mp hm
    exact mem_sUnion.mpr ⟨V,hv,h V hv h'⟩

theorem bitPair : SierpinskiPair Bit.{u} := by
  let a : Bit.{u} := ⟨true⟩
  let b : Bit.{u} := ⟨false⟩
  have h : b ≠ a := by
    intro e
    have h' : false = true := congrArg ULift.down e
    contradiction
  exact ⟨a,b,fun _ hv => hv,{a},fun he => (h he).elim,rfl,h⟩

def EvalOpen (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
    (t : TopologicalSpace C(A,B)) : Prop :=
  @Continuous (C(A,B) × A) B (@instTopologicalSpaceProd _ _ t inferInstance)
    inferInstance (fun z => z.1 z.2)

theorem allEvalI :
    AllConcordant Y ↔ ∀ (B : Type u) [TopologicalSpace B], EvalOpen Y B (isTopology Y B) := by
  constructor
  · intro h B _
    exact productForcesEvaluation bitPair (h _)
  · intro h B _
    exact le_antisymm (split_le_conjoining _ (h B)) (split_finest _ isbell_splitting)

theorem allEvalK :
    AllHarmonic Y ↔ ∀ (B : Type u) [TopologicalSpace B], EvalOpen Y B (coTopology Y B) := by
  constructor
  · intro h B _
    rw [(h B).1]
    exact allEvalI.mp (fun A _ => (h A).2) B
  · intro h B _
    have h1 : splitTopology Y B ≤ isTopology Y B := split_finest _ isbell_splitting
    have h2 : isTopology Y B ≤ coTopology Y B := is_finer_co
    have h3 : coTopology Y B ≤ splitTopology Y B := split_le_conjoining _ (h B)
    exact ⟨le_antisymm (h3.trans h1) h2,le_antisymm (h2.trans h3) h1⟩

theorem P77_product :
    (Concordant Y T → AllConcordant Y) ↔
    obstruction Y T (isSubbase Y T) ∨ Concordant Y (Y × Bit.{u}) := by
  rw [isFailure,productConcordance bitPair]
  exact imp_iff_not_or

theorem P78_product :
    (P68.HarmonicFor Y T → AllHarmonic Y) ↔
    obstruction Y T (coSubbase Y T) ∨ P68.HarmonicFor Y (Y × Bit.{u}) := by
  rw [coFailure,productHarmonicity bitPair]
  exact imp_iff_not_or

theorem familyInter {H J : Set (Set Y)} (hh : CompactFamily H) (hj : CompactFamily J) :
    CompactFamily (H ∩ J) := by
  classical
  refine ⟨fun U h => hh.1 U h.1,fun U h V hv hs' =>
    ⟨hh.2.1 U h.1 V hv hs',hj.2.1 U h.2 V hv hs'⟩,?_⟩
  intro C hC h
  obtain ⟨F,hF,hf⟩ := hh.2.2 C hC h.1
  obtain ⟨G,hG,hg⟩ := hj.2.2 C hC h.2
  have sub : ∀ V ∈ F ∪ G, V ∈ C :=
    fun V hv => (Finset.mem_union.mp hv).elim (hF V) (hG V)
  have ho : IsOpen (⋃₀ (↑(F ∪ G) : Set (Set Y))) :=
    isOpen_sUnion fun V hv => hC V (sub _ hv)
  exact ⟨F ∪ G,sub,hh.2.1 _ hf _ ho (sUnion_mono (by simp)),
    hj.2.1 _ hg _ ho (sUnion_mono (by simp))⟩

def LocalFamily (A : Type u) [TopologicalSpace A] : Prop :=
  ∀ U : Set A, IsOpen U → ∀ x ∈ U, ∃ V : Set A, IsOpen V ∧ x ∈ V ∧
    ∃ H : Set (Set A), CompactFamily H ∧ U ∈ H ∧ ∀ B ∈ H, V ⊆ B

include hs in
theorem traceFamily (U : Set Y) (hu : IsOpen U) (A : Set C(Y,S))
    (ha : @IsOpen _ (isTopology Y S) A)
    (hf : (⟨_,indicator_cont p q hs U hu⟩ : C(Y,S)) ∈ A) :
    ∃ H : Set (Set Y), CompactFamily H ∧ U ∈ H ∧
      ∀ B ∈ H, ∀ hB : IsOpen B, (⟨_,indicator_cont p q hs B hB⟩ : C(Y,S)) ∈ A := by
  classical
  change GenerateOpen (isSubbase Y S) A at ha
  induction ha with
  | basic A h =>
    obtain ⟨J,D,hj,hd,rfl⟩ := h
    change FunctionCertificates.indicator p q U ⁻¹' D ∈ J at hf
    by_cases h : p ∈ D ∧ q ∉ D
    · have he (B : Set Y) : FunctionCertificates.indicator p q B ⁻¹' D = B := by
        ext x; by_cases hx : x ∈ B <;> simp [FunctionCertificates.indicator,hx,h.1,h.2]
      rw [he] at hf
      refine ⟨J,hj,hf,fun B hb _ => ?_⟩
      change FunctionCertificates.indicator p q B ⁻¹' D ∈ J
      rwa [he]
    · refine ⟨compactGenerator ∅,generator_compact _ isCompact_empty,⟨hu,empty_subset _⟩,
        fun B _ hB => ?_⟩
      change FunctionCertificates.indicator p q B ⁻¹' D ∈ J
      apply hj.2.1 _ hf _ (hd.preimage (indicator_cont p q hs B hB))
      intro x hx
      have hp : p ∈ D := by
        by_cases hxu : x ∈ U
        · simpa [FunctionCertificates.indicator,hxu] using hx
        · apply hs D hd
          simpa [FunctionCertificates.indicator,hxu] using hx
      have hq : q ∈ D := Classical.byContradiction fun hn => h ⟨hp,hn⟩
      by_cases hxb : x ∈ B <;> simp [FunctionCertificates.indicator,hxb,hp,hq]
  | univ => exact ⟨compactGenerator ∅,generator_compact _ isCompact_empty,
      ⟨hu,empty_subset _⟩,fun _ _ _ => trivial⟩
  | inter _ _ _ _ h1 h2 =>
    obtain ⟨H,hH,hu1,hb⟩ := h1 hf.1
    obtain ⟨J,hJ,hu2,hc⟩ := h2 hf.2
    exact ⟨H ∩ J,familyInter hH hJ,⟨hu1,hu2⟩,fun B hB ho =>
      ⟨hb B hB.1 ho,hc B hB.2 ho⟩⟩
  | sUnion C _ ih =>
    obtain ⟨R,hr,hf'⟩ := mem_sUnion.mp hf
    obtain ⟨H,hH,hU,h⟩ := ih R hr hf'
    exact ⟨H,hH,hU,fun B hb ho => mem_sUnion.mpr ⟨R,hr,h _ hb ho⟩⟩

theorem concordanceLocal : AllConcordant Y ↔ LocalFamily Y := by
  classical
  rw [allEvalI]
  constructor
  · intro h U hu x hx
    obtain ⟨a,b,hab,D,hd,ha,hb⟩ := bitPair.{u}
    letI : TopologicalSpace C(Y,Bit.{u}) := isTopology Y Bit.{u}
    let f : C(Y,Bit.{u}) := ⟨_,indicator_cont a b hab U hu⟩
    have he : Continuous (fun r : C(Y,Bit.{u}) × Y => r.1 r.2) := h _
    have hfx : f x ∈ D := by simp [f,FunctionCertificates.indicator,hx,ha]
    obtain ⟨A,V,hA,hV,hf,hxV,hsub⟩ := isOpen_prod_iff.mp (hd.preimage he) f x hfx
    obtain ⟨H,hH,hU,ht⟩ := traceFamily a b hab U hu A hA hf
    refine ⟨V,hV,hxV,H,hH,hU,fun B hB y hy => ?_⟩
    have hm : FunctionCertificates.indicator a b B y ∈ D :=
      hsub (show (⟨_,indicator_cont a b hab B (hH.1 _ hB)⟩,y) ∈ A ×ˢ V from
        ⟨ht _ hB (hH.1 _ hB),hy⟩)
    by_contra hn
    exact hb (by simpa [FunctionCertificates.indicator,hn] using hm)
  · intro h B _
    letI : TopologicalSpace C(Y,B) := isTopology Y B
    apply continuous_def.mpr
    intro D hd
    apply isOpen_prod_iff.mpr
    intro f x hx
    obtain ⟨V,hv,hxv,H,hH,hf,hsub⟩ := h _ (hd.preimage f.continuous) x hx
    have ht : IsOpen (isTest H D : Set C(Y,B)) :=
      isOpen_generateFrom_of_mem ⟨H,D,hH,hd,rfl⟩
    exact ⟨_,V,ht,hv,hf,hxv,fun z hz => hsub (z.1 ⁻¹' D) hz.1 hz.2⟩

theorem harmonicLocal : AllHarmonic Y ↔ LocallyCompactSpace Y := by
  constructor
  · intro h
    have hi : LocalFamily Y := concordanceLocal.mp (fun B _ => (h B).2)
    obtain ⟨a,b,hab,D,hd,ha,hb⟩ := bitPair.{u}
    have hc : Consonant Y := (sierpinski_topology_detector a b hab D hd ha hb).mp (h _).1
    constructor
    intro x N hn
    obtain ⟨U,hun,hu,hxu⟩ := mem_nhds_iff.mp hn
    obtain ⟨V,hv,hxv,H,hH,hU,hsub⟩ := hi U hu x hxu
    obtain ⟨K,hk,hku,hg⟩ := hc H hH U hU
    let A : Set Y := {y | ∀ B : Set Y, IsOpen B → K ⊆ B → y ∈ B}
    have hka : K ⊆ A := fun _ hy _ _ h' => h' hy
    have hva : V ⊆ A := fun _ hy B ho ht => hsub B (hg B ho ht) hy
    refine ⟨A,Filter.mem_of_superset (hv.mem_nhds hxv) hva,
      fun _ hy => hun (hy U hu hku),?_⟩
    apply isCompact_iff_finite_subcover.mpr
    intro ι B ho hcov
    obtain ⟨t,ht⟩ := hk.elim_finite_subcover B ho (hka.trans hcov)
    exact ⟨t,fun _ hy => hy _ (isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i) ht⟩
  · intro h B _
    exact lc_all_three


/-- Every open cover of U has a finite part covering V. -/
def Below (V U : Set Y) : Prop :=
  ∀ C : Set (Set Y), (∀ B ∈ C, IsOpen B) → U ⊆ ⋃₀ C →
    ∃ F : Finset (Set Y), (∀ B ∈ F, B ∈ C) ∧ V ⊆ ⋃₀ (↑F : Set (Set Y))

def CoreCompact (A : Type u) [TopologicalSpace A] : Prop :=
  ∀ U : Set A, IsOpen U → ∀ x ∈ U, ∃ V : Set A, IsOpen V ∧ x ∈ V ∧ Below V U

theorem belowMono {A B C D : Set Y} (h : Below B C) (ha : A ⊆ B) (hd : C ⊆ D) :
    Below A D := by
  intro E he hc
  obtain ⟨F,hF,hb⟩ := h E he (hd.trans hc)
  exact ⟨F,hF,ha.trans hb⟩

theorem belowFinite {U : Set Y} (F : Finset (Set Y))
    (h : ∀ B ∈ F, Below B U) : Below (⋃₀ (↑F : Set (Set Y))) U := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro C _ _
    exact ⟨∅,by simp,Subset.rfl⟩
  | @insert A F _ ih =>
    intro C hc hu
    obtain ⟨L,hL,ha⟩ := h A (Finset.mem_insert_self _ _) C hc hu
    obtain ⟨N,hN,hf⟩ := ih (fun B hb => h B (Finset.mem_insert_of_mem hb)) C hc hu
    refine ⟨L ∪ N,fun B hb => (Finset.mem_union.mp hb).elim (hL B) (hN B),?_⟩
    rw [Finset.coe_insert,sUnion_insert,Finset.coe_union,sUnion_union]
    exact union_subset_union ha hf

theorem interpolate (h : CoreCompact Y) {V U : Set Y} (hu : IsOpen U) (hv : Below V U) :
    ∃ W : Set Y, IsOpen W ∧ Below V W ∧ Below W U := by
  classical
  let C : Set (Set Y) := {B | IsOpen B ∧ ∃ A : Set Y, IsOpen A ∧ Below B A ∧ Below A U}
  have hc : U ⊆ ⋃₀ C := by
    intro x hx
    obtain ⟨A,ha,hxa,ha'⟩ := h U hu x hx
    obtain ⟨B,hb,hxb,hb'⟩ := h A ha x hxa
    exact mem_sUnion.mpr ⟨B,⟨hb,A,ha,hb',ha'⟩,hxb⟩
  obtain ⟨F,hF,hf⟩ := hv C (fun _ hb => hb.1) hc
  choose A ha hb hk using fun B : F => (hF B.val B.property).2
  let G := F.attach.image A
  let W := ⋃₀ (↑G : Set (Set Y))
  have hg (B : Set Y) (hB : B ∈ G) : IsOpen B ∧ Below B U := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    exact ⟨ha i,hk i⟩
  refine ⟨W,isOpen_sUnion (fun B ht => (hg B ht).1),?_,belowFinite G (fun B ht => (hg B ht).2)⟩
  apply belowMono (B := ⋃₀ (↑F : Set (Set Y))) _ hf Subset.rfl
  apply belowFinite
  intro B hB
  let i : F := ⟨B,hB⟩
  exact belowMono (hb i) Subset.rfl
    (subset_sUnion_of_mem (show A i ∈ (↑G : Set (Set Y)) from
      Finset.mem_image_of_mem A (Finset.mem_attach F i)))

theorem localCore : LocalFamily Y ↔ CoreCompact Y := by
  classical
  constructor
  · intro h U hu x hx
    obtain ⟨V,hv,hxv,H,hH,hh,hs'⟩ := h U hu x hx
    refine ⟨V,hv,hxv,fun C hc hcov => ?_⟩
    obtain ⟨F,hF,hf⟩ := hH.2.2 C hc (hH.2.1 U hh _ (isOpen_sUnion hc) hcov)
    exact ⟨F,hF,hs' _ hf⟩
  · intro h U hu x hx
    obtain ⟨V,hv,hxv,hb⟩ := h U hu x hx
    let H : Set (Set Y) := {B | IsOpen B ∧ Below V B}
    refine ⟨V,hv,hxv,H,?_,⟨hu,hb⟩,?_⟩
    · refine ⟨fun _ hh => hh.1,fun _ hh _ ho ht => ⟨ho,belowMono hh.2 Subset.rfl ht⟩,?_⟩
      intro C hc hh
      obtain ⟨W,_,hvw,hw'⟩ := interpolate h hh.1 hh.2
      obtain ⟨F,hF,hf⟩ := hw' C hc Subset.rfl
      exact ⟨F,hF,isOpen_sUnion (fun B ht => hc B (hF B ht)),belowMono hvw Subset.rfl hf⟩
    · intro B hh
      obtain ⟨F,hF,hf⟩ := hh.2 {B} (by rintro _ rfl; exact hh.1) (by simp)
      exact hf.trans (sUnion_subset fun A ha => by rw [show A = B from hF _ ha])

theorem concordanceCore : AllConcordant Y ↔ CoreCompact Y :=
  concordanceLocal.trans localCore

theorem P77_book :
    (Concordant Y T → AllConcordant Y) ↔
    CoreCompact Y ∨ obstruction Y T (isSubbase Y T) := by
  rw [← concordanceCore,isFailure,or_comm]
  exact imp_iff_not_or

theorem P78_book :
    (P68.HarmonicFor Y T → AllHarmonic Y) ↔
    LocallyCompactSpace Y ∨ obstruction Y T (coSubbase Y T) := by
  rw [← harmonicLocal,coFailure,or_comm]
  exact imp_iff_not_or

theorem P77_assuming (h : Concordant Y T) :
    (Concordant Y T → AllConcordant Y) ↔ CoreCompact Y :=
  ⟨fun f => concordanceCore.mp (f h),fun l _ => concordanceCore.mpr l⟩

theorem P78_assuming (h : P68.HarmonicFor Y T) :
    (P68.HarmonicFor Y T → AllHarmonic Y) ↔ LocallyCompactSpace Y :=
  ⟨fun f => harmonicLocal.mp (f h),fun l _ => harmonicLocal.mpr l⟩

#print axioms pullDiagonal
#print axioms readConstant
#print axioms moving
#print axioms codeContinuous
#print axioms productForcesEvaluation
#print axioms productConcordance
#print axioms productHarmonicity
#print axioms coPost
#print axioms harmonicRetract
#print axioms P77_retract
#print axioms P78_retract
#print axioms splitNatural
#print axioms finiteLocal
#print axioms obstruction_iff
#print axioms isFailure
#print axioms coFailure
#print axioms bitPair
#print axioms allEvalI
#print axioms allEvalK
#print axioms P77_product
#print axioms P78_product
#print axioms familyInter
#print axioms traceFamily
#print axioms concordanceLocal
#print axioms harmonicLocal
#print axioms belowMono
#print axioms belowFinite
#print axioms interpolate
#print axioms localCore
#print axioms concordanceCore
#print axioms P77_book
#print axioms P78_book
#print axioms P77_assuming
#print axioms P78_assuming
end DomainTest
