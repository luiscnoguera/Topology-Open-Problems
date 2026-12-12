import Mathlib

namespace P42CompactProduct

open Set Filter Topology
universe u v w
variable {X : Type u} {K : Type v}
variable [TopologicalSpace X] [TopologicalSpace K]

def Star {T : Type*} (U : Set (Set T)) (A : Set T) : Set T :=
  {x | ∃ W ∈ U, x ∈ W ∧ (W ∩ A).Nonempty}

def Iter {T : Type*} (U : Set (Set T)) : ℕ → Set T → Set T
  | 0, A => A
  | n+1, A => Star U (Iter U n A)

theorem iter_mono {T : Type*} (U : Set (Set T)) (n : ℕ)
    {A B : Set T} (h : A ⊆ B) : Iter U n A ⊆ Iter U n B := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro t ⟨W,hW,ht,z,hz,hA⟩
    exact ⟨W,hW,ht,z,hz,ih hA⟩

def OpenCover {T : Type*} [TopologicalSpace T] (U : Set (Set T)) : Prop :=
  (∀ W ∈ U, IsOpen W) ∧ ∀ t : T, ∃ W ∈ U, t ∈ W

def HalfLevel (X : Type u) [TopologicalSpace X] (m : ℕ) : Prop :=
  ∀ U : Set (Set X), OpenCover U →
    ∃ (I : Type u) (P : I → Set X),
      (∀ i, IsOpen (P i)) ∧ (⋃ i, P i = univ) ∧ LocallyFinite P ∧
        ∀ i, ∃ C ∈ U, P i ⊆ Iter U m C

def slice (A : Set X) (k : K) : Set (X × K) := A ×ˢ {k}

/-- A compact vertical fiber has finitely many labels over one common
horizontal neighborhood. The labels are from the original cover. -/
theorem compact_vertical_chart [CompactSpace K] (U : Set (Set (X × K)))
    (hU : OpenCover U) (x : X) :
    ∃ (W : Set X) (S : Finset K) (V : K → Set K) (C : K → Set (X × K)),
      IsOpen W ∧ x ∈ W ∧ (∀ k, IsOpen (V k)) ∧
        (⋃ k ∈ S, V k = univ) ∧ (∀ k ∈ S, C k ∈ U ∧ W ×ˢ V k ⊆ C k) := by
  classical
  have hex (k : K) : ∃ (H : Set X) (V : Set K) (C : Set (X × K)),
      IsOpen H ∧ x ∈ H ∧ IsOpen V ∧ k ∈ V ∧ C ∈ U ∧ H ×ˢ V ⊆ C := by
    obtain ⟨C,hC,hp⟩ := hU.2 (x,k)
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp ((hU.1 C hC).mem_nhds hp)
    exact ⟨interior A,interior B,C,isOpen_interior,mem_interior_iff_mem_nhds.mpr hA,
      isOpen_interior,mem_interior_iff_mem_nhds.mpr hB,hC,
      (Set.prod_mono interior_subset interior_subset).trans hAB⟩
  choose H V C hHo hxH hVo hkV hC hbox using hex
  have hcov : (univ : Set K) ⊆ ⋃ k : K, V k :=
    fun k _ => mem_iUnion.mpr ⟨k,hkV k⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover V hVo hcov
  let W : Set X := ⋂ k ∈ S, H k
  have hWo : IsOpen W := S.finite_toSet.isOpen_biInter (fun k _ => hHo k)
  have hxW : x ∈ W := mem_iInter.mpr fun k => mem_iInter.mpr fun _ => hxH k
  refine ⟨W,S,V,C,hWo,hxW,hVo,eq_univ_of_forall fun k => hS (mem_univ k),?_⟩
  intro k hk
  exact ⟨hC k,(Set.prod_mono (fun z hz => mem_iInter.mp (mem_iInter.mp hz k) hk)
    Subset.rfl).trans (hbox k)⟩

-- Each point-star path lifts with its length and vertical coordinate fixed.
omit [TopologicalSpace X] [TopologicalSpace K] in
theorem lift_horizontal_iter (W : Set (Set X)) (U : Set (Set (X × K)))
    (liftLabel : ∀ H ∈ W, ∀ k : K, ∃ C ∈ U, slice H k ⊆ C)
    (n : ℕ) (A : Set X) (x : X) (k : K) :
    x ∈ Iter W n A → (x,k) ∈ Iter U n (slice A k) := by
  induction n generalizing x with
  | zero => intro hx; exact ⟨hx,rfl⟩
  | succ n ih =>
    rintro ⟨H,hH,hx,z,hzH,hzA⟩
    obtain ⟨C,hC,hsub⟩ := liftLabel H hH k
    exact ⟨C,hC,hsub ⟨hx,rfl⟩,(z,k),hsub ⟨hzH,rfl⟩,ih z hzA⟩

-- The starting label is shared, even when each path holds a different height fixed.
omit [TopologicalSpace X] [TopologicalSpace K] in
theorem lift_gated_box (W : Set (Set X)) (U : Set (Set (X × K)))
    (liftLabel : ∀ H ∈ W, ∀ k : K, ∃ C ∈ U, slice H k ⊆ C)
    (n : ℕ) {A : Set X} {V : Set K} {C : Set (X × K)}
    (hbox : A ×ˢ V ⊆ C) :
    Iter W n A ×ˢ V ⊆ Iter U n C := by
  rintro ⟨x,k⟩ ⟨hx,hk⟩
  apply iter_mono U n (A := slice A k) ?_ (lift_horizontal_iter W U liftLabel n A x k hx)
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  have htk : t = k := ht
  subst t
  exact hbox ⟨hz,hk⟩

/-- The forward, all-cover half-integer transfer through a compact product. -/
theorem halfLevel_prod_compact [CompactSpace K] {m : ℕ} (hX : HalfLevel X m) :
    HalfLevel (X × K) m := by
  classical
  intro U hU
  choose W S V C hWo hxW hVo hVcov hC using fun x => compact_vertical_chart U hU x
  let L : Set (Set X) := range W
  have hcL : OpenCover L := by
    constructor
    · rintro _ ⟨x,rfl⟩; exact hWo x
    · intro x; exact ⟨W x,⟨x,rfl⟩,hxW x⟩
  have hLift (H : Set X) (hH : H ∈ L) (k : K) :
      ∃ B ∈ U, slice H k ⊆ B := by
    obtain ⟨x,rfl⟩ := hH
    have hk : k ∈ ⋃ j ∈ S x, V x j := by rw [hVcov x]; trivial
    obtain ⟨j,hj⟩ := mem_iUnion.mp hk
    obtain ⟨hjS,hkj⟩ := mem_iUnion.mp hj
    refine ⟨C x j,(hC x j hjS).1,?_⟩
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    have htk : t = k := ht
    subst t
    exact (hC x j hjS).2 ⟨hz,hkj⟩
  obtain ⟨I,P,hPo,hPcov,hPlf,hPref⟩ := hX L hcL
  have hex (i : I) : ∃ x, P i ⊆ Iter L m (W x) := by
    obtain ⟨B,⟨x,rfl⟩,h⟩ := hPref i
    exact ⟨x,h⟩
  choose a ha using hex
  let J : Type (max u v) := Σ i : I, (S (a i) : Set K)
  let R (j : J) : Set (X × K) := P j.1 ×ˢ V (a j.1) j.2.val
  refine ⟨J,R,fun j => (hPo j.1).prod (hVo (a j.1) _),?_,?_,?_⟩
  · apply eq_univ_of_forall
    rintro ⟨x,k⟩
    have hx : x ∈ ⋃ i, P i := by rw [hPcov]; trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hk : k ∈ ⋃ j ∈ S (a i), V (a i) j := by rw [hVcov (a i)]; trivial
    obtain ⟨j,hj⟩ := mem_iUnion.mp hk
    obtain ⟨hjS,hkj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨i,⟨j,hjS⟩⟩,hi,hkj⟩
  · intro p
    have hfst : LocallyFinite (fun i => Prod.fst ⁻¹' P i : I → Set (X × K)) :=
      hPlf.preimage_continuous continuous_fst
    obtain ⟨O,hO,hfin⟩ := hfst p
    let toJ (i : I) (j : (S (a i) : Set K)) : J := ⟨i,j⟩
    have hB : (⋃ i ∈ {i | (Prod.fst ⁻¹' P i ∩ O).Nonempty}, range (toJ i)).Finite :=
      hfin.biUnion (t := fun i => range (toJ i)) fun i _ => by
        haveI : Finite (S (a i) : Set K) := (S (a i)).finite_toSet
        exact finite_range (toJ i)
    refine ⟨O,hO,hB.subset ?_⟩
    intro j hj
    obtain ⟨z,hzR,hzO⟩ := hj
    exact mem_iUnion.mpr ⟨j.1,mem_iUnion.mpr ⟨⟨z,hzR.1,hzO⟩,⟨j.2,rfl⟩⟩⟩
  · intro j
    have hbox := hC (a j.1) j.2.val j.2.property
    exact ⟨_,hbox.1,(Set.prod_mono (ha j.1) Subset.rfl).trans
      (lift_gated_box L U hLift m hbox.2)⟩

theorem star_preimage {T S : Type*} (f : T → S) (h : Function.Surjective f)
    (U : Set (Set S)) (A : Set S) :
    Star ((fun B : Set S => f ⁻¹' B) '' U) (f ⁻¹' A) = f ⁻¹' Star U A := by
  ext x
  constructor
  · rintro ⟨V,⟨B,hB,rfl⟩,hx,z,hzB,hzA⟩
    exact ⟨B,hB,hx,f z,hzB,hzA⟩
  · rintro ⟨B,hB,hx,z,hzB,hzA⟩
    obtain ⟨t,rfl⟩ := h z
    exact ⟨f ⁻¹' B,⟨B,hB,rfl⟩,hx,t,hzB,hzA⟩

theorem iter_preimage {T S : Type*} (f : T → S) (h : Function.Surjective f)
    (U : Set (Set S)) (A : Set S) (n : ℕ) :
    Iter ((fun B : Set S => f ⁻¹' B) '' U) n (f ⁻¹' A) = f ⁻¹' Iter U n A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Iter, ih, star_preimage f h]

/-- A retract reflects all half-integer levels. The duplicate lifted
pieces are merged by choosing one original representative per set. -/
theorem halfLevel_retract (f : X → K) (e : K → X) (hf : Continuous f)
    (he : Continuous e) (hfe : Function.LeftInverse f e) {m : ℕ} (hX : HalfLevel X m) :
    HalfLevel K m := by
  classical
  intro U hU
  let liftU : Set (Set X) := (fun B : Set K => f ⁻¹' B) '' U
  have hcover : OpenCover liftU := by
    constructor
    · rintro V ⟨B,hB,rfl⟩
      exact (hU.1 B hB).preimage hf
    · intro x
      obtain ⟨B,hB,hx⟩ := hU.2 (f x)
      exact ⟨f ⁻¹' B,⟨B,hB,rfl⟩,hx⟩
  obtain ⟨I,P,hPo,hPc,hPlf,hPr⟩ := hX liftU hcover
  let Q (i : I) := e ⁻¹' P i
  let J : Set (Set K) := range Q
  have hex (B : J) : ∃ i, Q i = B.val := B.property
  choose rep hrep using hex
  have hrep_inj : Function.Injective rep := by
    intro A B h
    apply Subtype.ext
    rw [← hrep A, ← hrep B, h]
  have hQlf : LocallyFinite Q := hPlf.preimage_continuous he
  have hJlf : LocallyFinite (fun B : J => B.val) := by
    have h := hQlf.comp_injective hrep_inj
    simpa only [Function.comp_def,hrep] using h
  refine ⟨J,Subtype.val,?_,?_,hJlf,?_⟩
  · intro B
    rw [← hrep B]
    exact (hPo _).preimage he
  · refine eq_univ_of_forall fun y => ?_
    have hy : e y ∈ ⋃ i, P i := by rw [hPc]; trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨Q i,⟨i,rfl⟩⟩,hi⟩
  · intro B
    obtain ⟨_,⟨C,hC,rfl⟩,hs⟩ := hPr (rep B)
    have hsub : P (rep B) ⊆ f ⁻¹' Iter U m C := by
      simpa only [liftU, iter_preimage f hfe.surjective] using hs
    refine ⟨C,hC,?_⟩
    intro y hy
    have hEy : e y ∈ P (rep B) := by
      change y ∈ Q (rep B)
      rwa [hrep B]
    have hfy : f (e y) ∈ Iter U m C := hsub hEy
    exact (hfe y) ▸ hfy

theorem halfLevel_prod_compact_iff [CompactSpace K] [Nonempty K] (m : ℕ) :
    HalfLevel (X × K) m ↔ HalfLevel X m := by
  constructor
  · intro h
    let k : K := Classical.choice ‹Nonempty K›
    exact halfLevel_retract Prod.fst (fun x => (x,k)) continuous_fst
      (continuous_id.prodMk continuous_const) (fun _ => rfl) h
  · exact halfLevel_prod_compact

/-- A closed open map supplies a finite label packet over each fiber.
Every retained label hits every fiber in the shrunken base window. -/
theorem perfect_label_packet (f : X → K) (hfOpen : IsOpenMap f) (hfClosed : IsClosedMap f)
    (U : Set (Set X)) (hU : OpenCover U) (y : K) (hc : IsCompact (f ⁻¹' {y})) :
    ∃ (W : Set K) (D : Finset (Set X)), IsOpen W ∧ y ∈ W ∧
      f ⁻¹' W ⊆ ⋃ C ∈ D, C ∧ (∀ C ∈ D, C ∈ U ∧ W ⊆ f '' C) := by
  classical
  let L : Set (Set X) := {C | C ∈ U ∧ (C ∩ f ⁻¹' {y}).Nonempty}
  have hLo (C : L) : IsOpen C.val := hU.1 _ C.property.1
  have hLcov : f ⁻¹' {y} ⊆ ⋃ C : L, C.val := by
    intro x hx
    obtain ⟨C,hC,hxC⟩ := hU.2 x
    exact mem_iUnion.mpr ⟨⟨C,hC,⟨x,hxC,hx⟩⟩,hxC⟩
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover (fun C : L => C.val) hLo hLcov
  let D : Finset (Set X) := F.image Subtype.val
  have hD (C : Set X) (hC : C ∈ D) : C ∈ L := by
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hC
    exact A.property
  let G : Set X := ⋃ C ∈ D, C
  have hGo : IsOpen G :=
    isOpen_iUnion fun C => isOpen_iUnion fun hC => hU.1 C (hD C hC).1
  have hGcov : f ⁻¹' {y} ⊆ G := by
    intro x hx
    obtain ⟨C,hxC⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hCF,hxC'⟩ := mem_iUnion.mp hxC
    exact mem_iUnion.mpr ⟨C.val,mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨C,hCF,rfl⟩,hxC'⟩⟩
  let N := (f '' Gᶜ)ᶜ
  have hNo : IsOpen N := (hfClosed _ hGo.isClosed_compl).isOpen_compl
  have hyN : y ∈ N := by
    rintro ⟨x,hx,hxy⟩
    exact hx (hGcov (by simpa using hxy))
  let W := N ∩ ⋂ C ∈ D, f '' C
  have hWo : IsOpen W := hNo.inter
    (D.finite_toSet.isOpen_biInter fun C hC => hfOpen C (hU.1 C (hD C hC).1))
  have hyW : y ∈ W := by
    refine ⟨hyN,mem_iInter.mpr fun C => mem_iInter.mpr fun hC => ?_⟩
    obtain ⟨x,hx,hxy⟩ := (hD C hC).2
    exact ⟨x,hx,hxy⟩
  refine ⟨W,D,hWo,hyW,?_,?_⟩
  · intro x hx
    by_contra hn
    exact hx.1 ⟨x,hn,rfl⟩
  · intro C hC
    exact ⟨(hD C hC).1,fun z hz => mem_iInter.mp (mem_iInter.mp hz.2 C) hC⟩

omit [TopologicalSpace X] [TopologicalSpace K] in
theorem lift_packet_iter (f : X → K) (W : Set (Set K)) (U : Set (Set X))
    (packet : ∀ V ∈ W, ∀ x, f x ∈ V → ∃ C ∈ U, x ∈ C ∧ V ⊆ f '' C)
    (n : ℕ) (A : Set K) :
    f ⁻¹' Iter W n A ⊆ Iter U n (f ⁻¹' A) := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rintro x ⟨V,hV,hx,z,hzV,hzA⟩
    obtain ⟨C,hC,hxC,hVf⟩ := packet V hV x hx
    obtain ⟨t,htC,rfl⟩ := hVf hzV
    exact ⟨C,hC,hxC,t,htC,ih hzA⟩

omit [TopologicalSpace X] in
theorem iter_mem_iUnion {ι : Type*} (U : Set (Set X)) (n : ℕ) (A : ι → Set X) (x : X) :
    x ∈ Iter U n (⋃ i, A i) ↔ ∃ i, x ∈ Iter U n (A i) := by
  induction n generalizing x with
  | zero => exact mem_iUnion
  | succ n ih =>
    constructor
    · rintro ⟨V,hV,hx,t,ht,htA⟩
      obtain ⟨i,hi⟩ := (ih t).mp htA
      exact ⟨i,V,hV,hx,t,ht,hi⟩
    · rintro ⟨i,V,hV,hx,t,ht,hi⟩
      exact ⟨V,hV,hx,t,ht,(ih t).mpr ⟨i,hi⟩⟩

omit [TopologicalSpace X] in
theorem star_isOpen {T : Type*} [TopologicalSpace T] (U : Set (Set T)) (hU : OpenCover U)
    (A : Set T) : IsOpen (Star U A) := by
  rw [show Star U A = ⋃ C : {C // C ∈ U ∧ (C ∩ A).Nonempty}, C.val by
    ext x; constructor
    · rintro ⟨C,hC,hx,ht⟩
      exact mem_iUnion.mpr ⟨⟨C,hC,ht⟩,hx⟩
    · intro h
      obtain ⟨C,hx⟩ := mem_iUnion.mp h
      exact ⟨C.val,C.property.1,hx,C.property.2⟩]
  exact isOpen_iUnion fun C => hU.1 _ C.property.1

theorem iter_open_of_member (U : Set (Set X)) (hU : OpenCover U) (m : ℕ)
    {C : Set X} (hC : C ∈ U) : IsOpen (Iter U m C) := by
  cases m with
  | zero => exact hU.1 _ hC
  | succ m => exact star_isOpen U hU _

/-- The open perfect-map version of the compact-product upper theorem. -/
theorem halfLevel_perfectOpen (f : X → K) (hf : Continuous f)
    (hopen : IsOpenMap f) (hclosed : IsClosedMap f)
    (hc : ∀ y : K, IsCompact (f ⁻¹' {y}))
    {m : ℕ} (hK : HalfLevel K m) : HalfLevel X m := by
  classical
  intro U hU
  choose W D hWo hyW hWcov hD using fun y => perfect_label_packet f hopen hclosed U hU y (hc y)
  let L : Set (Set K) := range W
  have hLo : OpenCover L := by
    constructor
    · rintro _ ⟨y,rfl⟩; exact hWo y
    · intro y; exact ⟨W y,⟨y,rfl⟩,hyW y⟩
  have hpack (V : Set K) (hV : V ∈ L) (x : X) (hx : f x ∈ V) :
      ∃ C ∈ U, x ∈ C ∧ V ⊆ f '' C := by
    obtain ⟨y,rfl⟩ := hV
    obtain ⟨C,hC⟩ := mem_iUnion.mp (hWcov y hx)
    obtain ⟨hCD,hxC⟩ := mem_iUnion.mp hC
    exact ⟨C,(hD y C hCD).1,hxC,(hD y C hCD).2⟩
  obtain ⟨I,P,hPo,hPc,hPlf,hPr⟩ := hK L hLo
  have hcenter (i : I) : ∃ y, P i ⊆ Iter L m (W y) := by
    obtain ⟨V,⟨y,rfl⟩,h⟩ := hPr i
    exact ⟨y,h⟩
  choose y hy using hcenter
  -- The index of the original locally finite family may have larger
  -- universe than X. Reindex by distinct outer pulled-back sets, with
  -- one representative chosen for each.
  let Q (i : I) : Set X := f ⁻¹' P i
  let J : Set (Set X) := range Q
  have hrep (A : J) : ∃ i, Q i = A.val := A.property
  choose rep hrep using hrep
  have hinj : Function.Injective rep := by
    intro A B h
    apply Subtype.ext
    rw [← hrep A, ← hrep B, h]
  have hJlf : LocallyFinite (fun A : J => A.val) := by
    have h := (hPlf.preimage_continuous hf).comp_injective hinj
    simpa only [Function.comp_def, Q, hrep] using h
  let s (A : J) := y (rep A)
  let T : Type u := Σ A : J, (D (s A) : Set (Set X))
  let R (t : T) : Set X := t.1.val ∩ Iter U m t.2.val
  have hA (A : J) : A.val ⊆ f ⁻¹' Iter L m (W (s A)) := by
    rw [← hrep A]
    exact preimage_mono (hy (rep A))
  refine ⟨T,R,?_,?_,?_,?_⟩
  · intro t
    have ho : IsOpen t.1.val := by
      rw [← hrep t.1]
      exact (hPo _).preimage hf
    exact ho.inter (iter_open_of_member U hU m (hD (s t.1) _ t.2.property).1)
  · refine eq_univ_of_forall fun x => ?_
    have hfx : f x ∈ ⋃ i, P i := by rw [hPc]; trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hfx
    let A : J := ⟨Q i,⟨i,rfl⟩⟩
    have hxA : x ∈ A.val := hi
    have hxstar := lift_packet_iter f L U hpack m (W (s A)) (hA A hxA)
    have hsub : f ⁻¹' W (s A) ⊆ ⋃ C : (D (s A) : Set (Set X)), C.val := by
      intro z hz
      obtain ⟨C,hC⟩ := mem_iUnion.mp (hWcov (s A) hz)
      obtain ⟨hCD,hzC⟩ := mem_iUnion.mp hC
      exact mem_iUnion.mpr ⟨⟨C,hCD⟩,hzC⟩
    obtain ⟨C,hxC⟩ := (iter_mem_iUnion U m (fun C : (D (s A) : Set (Set X)) => C.val) x).mp
      (iter_mono U m hsub hxstar)
    exact mem_iUnion.mpr ⟨⟨A,C⟩,hxA,hxC⟩
  · intro x
    obtain ⟨O,hO,hfin⟩ := hJlf x
    let toT (A : J) (C : (D (s A) : Set (Set X))) : T := ⟨A,C⟩
    have hb : (⋃ A ∈ {A : J | (A.val ∩ O).Nonempty}, range (toT A)).Finite :=
      hfin.biUnion (t := fun A => range (toT A)) fun A _ => by
        haveI : Finite (D (s A) : Set (Set X)) := (D (s A)).finite_toSet
        exact finite_range (toT A)
    refine ⟨O,hO,hb.subset ?_⟩
    intro t ht
    obtain ⟨z,hz,hzO⟩ := ht
    exact mem_iUnion.mpr ⟨t.1,mem_iUnion.mpr ⟨⟨z,hz.1,hzO⟩,⟨t.2,rfl⟩⟩⟩
  · intro t
    exact ⟨t.2.val,(hD (s t.1) _ t.2.property).1,inter_subset_right⟩

#print axioms compact_vertical_chart
#print axioms lift_horizontal_iter
#print axioms lift_gated_box
#print axioms halfLevel_prod_compact
#print axioms halfLevel_retract
#print axioms halfLevel_prod_compact_iff
#print axioms perfect_label_packet
#print axioms lift_packet_iter
#print axioms halfLevel_perfectOpen

end P42CompactProduct
