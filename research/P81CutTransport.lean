import P81CutCore
import P81RectangleTransfers

namespace P81CutTransport
open Set Topology
open P81Cut P81Rect TestSpaceCertificates FunctionCertificates DirectSplitting

variable {X L : Type} [TopologicalSpace X] [TopologicalSpace L]

def encode (f : C(X,ℝ)) : Cut X where
  lower q := f ⁻¹' Ioi (q : ℝ)
  upper q := f ⁻¹' Iio (q : ℝ)
  lower_open _ := isOpen_Ioi.preimage f.continuous
  upper_open _ := isOpen_Iio.preimage f.continuous
  lower_nonempty x := by
    obtain ⟨q,_,hq⟩ := exists_rat_btwn (show f x - 1 < f x by linarith)
    exact ⟨q,hq⟩
  upper_nonempty x := by
    obtain ⟨q,hq,_⟩ := exists_rat_btwn (show f x < f x + 1 by linarith)
    exact ⟨q,hq⟩
  lower_mono := by
    intro q r h x hx
    exact (show (q : ℝ) ≤ (r : ℝ) by exact_mod_cast h).trans_lt hx
  upper_mono := by
    intro q r h x hx
    exact hx.trans_le (show (q : ℝ) ≤ (r : ℝ) by exact_mod_cast h)
  lower_round := by
    intro q x hx
    obtain ⟨r,hqr,hr⟩ := exists_rat_btwn (show (q : ℝ) < f x from hx)
    exact ⟨r,by exact_mod_cast hqr,hr⟩
  upper_round := by
    intro q x hx
    obtain ⟨r,hr,hrq⟩ := exists_rat_btwn (show f x < (q : ℝ) from hx)
    exact ⟨r,by exact_mod_cast hrq,hr⟩
  disjoint := by
    intro q r h
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hle : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    change (q : ℝ) < f x at hx
    change f x < (r : ℝ) at hy
    exact (not_lt_of_ge hle) (hx.trans hy)
  cover := by
    intro q r h
    apply eq_univ_of_forall
    intro x
    have hqr : (q : ℝ) < (r : ℝ) := by exact_mod_cast h
    by_cases hx : (q : ℝ) < f x
    · exact Or.inl hx
    · exact Or.inr ((le_of_not_gt hx).trans_lt hqr)

noncomputable def decode (a : Cut X) : C(X,ℝ) :=
  ⟨value a,value_continuous a⟩

theorem decode_encode (f : C(X,ℝ)) : decode (encode f) = f := by
  apply cut_unique
  intro q
  ext x
  exact (lower_iff (encode f) x q).symm

theorem cut_extensional (a b : Cut X)
    (hl : a.lower = b.lower) (hu : a.upper = b.upper) : a = b := by
  cases a
  cases b
  cases hl
  cases hu
  rfl

theorem encode_decode (a : Cut X) : encode (decode a) = a := by
  have hl : (encode (decode a)).lower = a.lower := by
    funext q
    ext x
    exact (lower_iff a x q).symm
  have hu : (encode (decode a)).upper = a.upper := by
    funext q
    ext x
    exact (upper_iff a x q).symm
  exact cut_extensional _ _ hl hu

noncomputable def cutEquiv : Cut X ≃ C(X,ℝ) :=
  ⟨decode,encode,encode_decode,decode_encode⟩

def ray (s : Bool) (q : ℚ) : Set ℝ :=
  if s then Ioi (q : ℝ) else Iio (q : ℝ)

def cutRay (a : Cut X) (s : Bool) (q : ℚ) : Set X :=
  if s then a.lower q else a.upper q

theorem ray_open (s : Bool) (q : ℚ) : IsOpen (ray s q) := by
  cases s <;> simp [ray,isOpen_Ioi,isOpen_Iio]

theorem cutRay_eq (a : Cut X) (s : Bool) (q : ℚ) :
    cutRay a s q = decode a ⁻¹' ray s q := by
  cases s
  · ext x
    exact upper_iff a x q
  · ext x
    exact lower_iff a x q

abbrev RayIndex (a : Cut X) :=
  {i : X × ℚ × Bool // i.1 ∈ cutRay a i.2.2 i.2.1}

def CutCell (p : L → X) (V : Set X) (s : Bool) (q : ℚ) : Set (Cut X) :=
  {a | p ⁻¹' V ⊆ p ⁻¹' cutRay a s q}

omit [TopologicalSpace L] in
theorem cell_iff (p : L → X) (V : Set X) (a : Cut X) (s : Bool) (q : ℚ) :
    a ∈ CutCell p V s q ↔ decode a ∈ SourceRect p (p ⁻¹' V) (ray s q) := by
  change (p ⁻¹' V ⊆ p ⁻¹' cutRay a s q) ↔ _
  rw [cutRay_eq]
  rfl

def CutStep (p : L → X) (B : Set (Cut X)) : Set (Cut X) :=
  {a | ∃ V : RayIndex a → Set X,
    (∀ i, PatchOpen p (V i) ∧ i.1.1 ∈ V i ∧
      a ∈ CutCell p (V i) i.1.2.2 i.1.2.1) ∧
    FIP B (fun i => CutCell p (V i) i.1.2.2 i.1.2.1)}

theorem common_label_transport {A M I : Type} (e : A ≃ M)
    (B : Set A) (P : I → Set A) (R : I → Set M)
    (h : ∀ a i, a ∈ P i ↔ e a ∈ R i) :
    FIP B P ↔ FIP (e '' B) R := by
  constructor
  · intro H F
    obtain ⟨a,ha,haF⟩ := H F
    exact ⟨e a,⟨a,ha,rfl⟩,fun i hi => (h a i).mp (haF i hi)⟩
  · intro H F
    obtain ⟨g,⟨a,ha,rfl⟩,hg⟩ := H F
    exact ⟨a,ha,fun i hi => (h a i).mpr (hg i hi)⟩

#print axioms decode_encode
#print axioms encode_decode
#print axioms cutEquiv
#print axioms ray_open
#print axioms cutRay_eq
#print axioms cell_iff
#print axioms common_label_transport

-- The cut arrays are coordinates on the pulled-back frame: these equations
-- identify the actual source pieces, without assuming a quotient map.
omit [TopologicalSpace L] [TopologicalSpace X] in
theorem pullback_injective (p : L → X) (hs : Function.Surjective p) :
    Function.Injective (fun U : Set X => p ⁻¹' U) := by
  intro U V h
  ext x
  obtain ⟨l,rfl⟩ := hs x
  exact Set.ext_iff.mp h l

omit [TopologicalSpace L] in
theorem source_cut_injective (p : L → X) (hs : Function.Surjective p)
    (a b : Cut X) (h : ∀ s q, p ⁻¹' cutRay a s q = p ⁻¹' cutRay b s q) :
    a = b := by
  apply cut_extensional
  · funext q
    exact pullback_injective p hs (h true q)
  · funext q
    exact pullback_injective p hs (h false q)

theorem rational_interval_inside {W : Set ℝ} (hW : IsOpen W) {z : ℝ}
    (hz : z ∈ W) : ∃ q r : ℚ, (q : ℝ) < z ∧ z < (r : ℝ) ∧
      Ioo (q : ℝ) (r : ℝ) ⊆ W := by
  obtain ⟨e,he,hB⟩ := Metric.isOpen_iff.mp hW z hz
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show z-e<z by linarith)
  obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn (show z<z+e by linarith)
  refine ⟨q,r,hq2,hr1,?_⟩
  intro y hy
  apply hB
  rw [Metric.mem_ball,Real.dist_eq]
  have hyl := hy.1
  have hyu := hy.2
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

def toRectIndex (a : Cut X) (i : RayIndex a) : (Concrete X ℝ).Test (decode a) :=
  ⟨(i.1.1,ray i.1.2.2 i.1.2.1),ray_open _ _,
    by
      have h := i.2
      rw [cutRay_eq] at h
      exact h⟩

def leftIndex (a : Cut X) (x : X) (q : ℚ) (h : (q : ℝ) < decode a x) :
    RayIndex a :=
  ⟨(x,q,true),(lower_iff a x q).mpr h⟩

def rightIndex (a : Cut X) (x : X) (q : ℚ) (h : decode a x < (q : ℝ)) :
    RayIndex a :=
  ⟨(x,q,false),(upper_iff a x q).mpr h⟩

theorem patch_inter (p : L → X) {U V : Set X} (hU : PatchOpen p U)
    (hV : PatchOpen p V) : PatchOpen p (U ∩ V) :=
  ⟨hU.1.inter hV.1, hU.2.1.inter hV.2.1, hU.2.2.inter hV.2.2⟩

theorem cutStep_iff_patchStep (p : L → X) (B : Set (Cut X)) (a : Cut X) :
    a ∈ CutStep p B ↔ decode a ∈ PatchStep p (decode '' B) := by
  classical
  constructor
  · intro h
    obtain ⟨V,hV,hF⟩ := h
    have hchoose (j : (Concrete X ℝ).Test (decode a)) :
        ∃ q r : ℚ, (q : ℝ) < decode a j.1.1 ∧ decode a j.1.1 < (r : ℝ) ∧
          Ioo (q : ℝ) (r : ℝ) ⊆ j.1.2 :=
      rational_interval_inside j.2.1 j.2.2
    choose q r hq hr hsub using hchoose
    let lo := fun j => leftIndex a j.1.1 (q j) (hq j)
    let hi := fun j => rightIndex a j.1.1 (r j) (hr j)
    let U := fun j => V (lo j) ∩ V (hi j)
    have hpass (b : Cut X) (j : (Concrete X ℝ).Test (decode a))
        (hl : b ∈ CutCell p (V (lo j)) true (q j))
        (hh : b ∈ CutCell p (V (hi j)) false (r j)) :
        decode b ∈ SourceRect p (p ⁻¹' U j) j.1.2 := by
      have hleft := (cell_iff p _ b true _).mp hl
      have hright := (cell_iff p _ b false _).mp hh
      intro l hlU
      apply hsub j
      exact ⟨hleft l hlU.1,hright l hlU.2⟩
    refine ⟨U,?_,?_⟩
    · intro j
      exact ⟨patch_inter p (hV (lo j)).1 (hV (hi j)).1,
        ⟨(hV (lo j)).2.1,(hV (hi j)).2.1⟩,
        hpass a j (hV (lo j)).2.2 (hV (hi j)).2.2⟩
    · intro F
      obtain ⟨b,hb,hbF⟩ := hF (F.flatMap (fun j => [lo j,hi j]))
      refine ⟨decode b,⟨b,hb,rfl⟩,?_⟩
      intro j hj
      exact hpass b j
        (hbF (lo j) (List.mem_flatMap.mpr ⟨j,hj,by simp⟩))
        (hbF (hi j) (List.mem_flatMap.mpr ⟨j,hj,by simp⟩))
  · intro h
    obtain ⟨V,hV,hF⟩ := h
    refine ⟨fun i => V (toRectIndex a i),?_,?_⟩
    · intro i
      exact ⟨(hV (toRectIndex a i)).1,(hV (toRectIndex a i)).2.1,
        (cell_iff p _ a _ _).mpr (hV (toRectIndex a i)).2.2⟩
    · intro F
      obtain ⟨g,⟨b,hb,rfl⟩,hg⟩ := hF (F.map (toRectIndex a))
      refine ⟨b,hb,?_⟩
      intro i hi
      exact (cell_iff p _ b _ _).mpr
        (hg (toRectIndex a i) (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem stable_iff (p : L → X) (B : Set (Cut X)) :
    CutStep p B ⊆ B ↔ PatchStep p (decode '' B) ⊆ decode '' B := by
  constructor
  · intro h g hg
    let a := encode g
    have he : decode a = g := decode_encode g
    have ha : a ∈ CutStep p B := (cutStep_iff_patchStep p B a).mpr (he.symm ▸ hg)
    exact ⟨a,h ha,he⟩
  · intro h a ha
    obtain ⟨b,hb,he⟩ := h ((cutStep_iff_patchStep p B a).mp ha)
    have hab : b = a := (cutEquiv (X:=X)).injective he
    exact hab ▸ hb

abbrev Intervals := Finset (ℚ × ℚ)

def rangeExpr (J : Intervals) : Set ℝ :=
  ⋃ t ∈ J, Ioo (t.1 : ℝ) (t.2 : ℝ)

def cutExpr (a : Cut X) (J : Intervals) : Set X :=
  ⋃ t ∈ J, a.lower t.1 ∩ a.upper t.2

theorem rangeExpr_open (J : Intervals) : IsOpen (rangeExpr J) := by
  apply isOpen_iUnion
  intro t
  apply isOpen_iUnion
  intro _
  exact isOpen_Ioo

theorem cutExpr_eq (a : Cut X) (J : Intervals) :
    cutExpr a J = decode a ⁻¹' rangeExpr J := by
  ext x
  simp only [cutExpr,rangeExpr,mem_iUnion,mem_inter_iff,mem_preimage,mem_Ioo]
  constructor
  · rintro ⟨t,ht,hl,hu⟩
    exact ⟨t,ht,(lower_iff a x t.1).mp hl,(upper_iff a x t.2).mp hu⟩
  · rintro ⟨t,ht,hl,hu⟩
    exact ⟨t,ht,(lower_iff a x t.1).mpr hl,(upper_iff a x t.2).mpr hu⟩

theorem rational_range_refine (H : Set (Set X)) (hH : CompactFamily H)
    (f : C(X,ℝ)) (W : Set ℝ) (hW : IsOpen W) (hf : f ⁻¹' W ∈ H) :
    ∃ J : Intervals, rangeExpr J ⊆ W ∧ f ⁻¹' rangeExpr J ∈ H := by
  classical
  let C : Set (Set ℝ) := {V | ∃ t : ℚ × ℚ,
    V = Ioo (t.1 : ℝ) (t.2 : ℝ) ∧ V ⊆ W}
  have hC : ∀ V ∈ C, IsOpen V := by
    intro V hV
    obtain ⟨t,he,_⟩ := hV
    rw [he]
    exact isOpen_Ioo
  have he : ⋃₀ C = W := by
    ext z
    constructor
    · rintro ⟨V,hV,hz⟩
      obtain ⟨_,_,hv⟩ := hV
      exact hv hz
    · intro hz
      obtain ⟨q,r,hq,hr,hsub⟩ := rational_interval_inside hW hz
      exact mem_sUnion.mpr ⟨Ioo (q : ℝ) (r : ℝ),⟨(q,r),rfl,hsub⟩,⟨hq,hr⟩⟩
  obtain ⟨F,hF,hFH⟩ := finite_range_refine H hH f C hC (he.symm ▸ hf)
  have hpair (V : F) : ∃ t : ℚ × ℚ,
      V.val = Ioo (t.1 : ℝ) (t.2 : ℝ) ∧ V.val ⊆ W := hF V.val V.property
  choose pick hp hsub using hpair
  let J : Intervals := F.attach.image pick
  have heq : rangeExpr J = ⋃₀ (↑F : Set (Set ℝ)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨t,ht⟩ := mem_iUnion.mp hz
      obtain ⟨htJ,hzt⟩ := mem_iUnion.mp ht
      obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp htJ
      exact mem_sUnion.mpr ⟨V.val,V.property,by rw [hp V]; exact hzt⟩
    · intro hz
      obtain ⟨V,hVF,hzV⟩ := mem_sUnion.mp hz
      let v : F := ⟨V,hVF⟩
      refine mem_iUnion.mpr ⟨pick v,mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,rfl⟩,?_⟩⟩
      rw [← hp v]
      exact hzV
  refine ⟨J,?_,heq.symm ▸ hFH⟩
  rw [heq]
  rintro z ⟨V,hVF,hz⟩
  exact hsub ⟨V,hVF⟩ hz

abbrev CutPacket (X : Type) := Finset (Set (Set X) × Intervals)

def CutPass (a : Cut X) (F : CutPacket X) : Prop :=
  ∀ t ∈ F, cutExpr a t.2 ∈ t.1

def CutObservers (F : CutPacket X) : Prop :=
  ∀ t ∈ F, CompactFamily t.1

def CutSeparates (B : Set (Cut X)) : Prop :=
  ∀ a ∉ B, ∃ F : CutPacket X, CutObservers F ∧ CutPass a F ∧
    ∀ b : Cut X, CutPass b F → b ∉ B

noncomputable def packetMap (F : CutPacket X) : Packet X := by
  classical
  exact F.image (fun t => (t.1,rangeExpr t.2))

theorem cutPass_packet (a : Cut X) (F : CutPacket X) :
    CutPass a F ↔ Pass (decode a) (packetMap F) := by
  classical
  unfold packetMap
  constructor
  · intro h t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    have h' := h s hs
    rw [cutExpr_eq] at h'
    exact h'
  · intro h t ht
    have h' := h (t.1,rangeExpr t.2) (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
    rw [cutExpr_eq]
    exact h'

theorem refine_packet (a : Cut X) (F : Packet X) (hF : ObserverPacket F)
    (ha : Pass (decode a) F) :
    ∃ G : CutPacket X, CutObservers G ∧ CutPass a G ∧
      ∀ b : Cut X, CutPass b G → Pass (decode b) F := by
  classical
  have hchoose (t : F) : ∃ J : Intervals, rangeExpr J ⊆ t.val.2 ∧
      decode a ⁻¹' rangeExpr J ∈ t.val.1 :=
    rational_range_refine _ (hF t.val t.property).1 _ _ (hF t.val t.property).2
      (ha t.val t.property)
  choose J hJ hacc using hchoose
  let G : CutPacket X := F.attach.image (fun t => (t.val.1,J t))
  refine ⟨G,?_,?_,?_⟩
  · intro t ht
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    exact (hF s.val s.property).1
  · intro t ht
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    change cutExpr a (J s) ∈ s.val.1
    rw [cutExpr_eq]
    exact hacc s
  · intro b hb t ht
    let s : F := ⟨t,ht⟩
    have hbJ := hb (s.val.1,J s) (Finset.mem_image.mpr ⟨s,Finset.mem_attach _ _,rfl⟩)
    change cutExpr b (J s) ∈ s.val.1 at hbJ
    rw [cutExpr_eq] at hbJ
    exact (hF t ht).1.2.1 _ hbJ _ ((hF t ht).2.preimage (decode b).continuous)
      (preimage_mono (hJ s))

theorem separates_iff (B : Set (Cut X)) :
    CutSeparates B ↔ ScottSeparates (decode '' B) := by
  classical
  constructor
  · intro h g hg
    let a := encode g
    have he : decode a = g := decode_encode g
    have ha : a ∉ B := fun ha => hg ⟨a,ha,he⟩
    obtain ⟨F,hF,haf,hsep⟩ := h a ha
    let G : Packet X := packetMap F
    refine ⟨G,?_,?_,?_⟩
    · intro t ht
      change t ∈ F.image (fun s => (s.1,rangeExpr s.2)) at ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨hF s hs,rangeExpr_open s.2⟩
    · rw [← he]
      exact (cutPass_packet a F).mp haf
    · intro b hb hmem
      obtain ⟨c,hc,rfl⟩ := hmem
      exact hsep c ((cutPass_packet c F).mpr hb) hc
  · intro h a ha
    have hna : decode a ∉ decode '' B := by
      rintro ⟨b,hb,he⟩
      exact ha (((cutEquiv (X:=X)).injective he) ▸ hb)
    obtain ⟨F,hF,haf,hsep⟩ := h (decode a) hna
    obtain ⟨G,hG,haG,himp⟩ := refine_packet a F hF haf
    exact ⟨G,hG,haG,fun b hb hmem => hsep (decode b) (himp b hb) ⟨b,hmem,rfl⟩⟩

def QCut (p : L → X) : Prop :=
  Continuous p ∧ Function.Surjective p ∧
    ∀ B : Set (Cut X), CutStep p B ⊆ B → CutSeparates B

theorem QCut_iff_QRect (p : L → X) : QCut p ↔ QRect p := by
  constructor
  · rintro ⟨hp,hs,h⟩
    refine ⟨hp,hs,?_⟩
    intro B hB
    let A : Set (Cut X) := decode ⁻¹' B
    have he : decode '' A = B := by
      ext g
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ha
      · intro hg
        exact ⟨encode g,by change decode (encode g) ∈ B; rw [decode_encode]; exact hg,
          decode_encode g⟩
    have hA : CutStep p A ⊆ A := (stable_iff p A).mpr (he.symm ▸ hB)
    have hsep := (separates_iff A).mp (h A hA)
    rw [he] at hsep
    exact hsep
  · rintro ⟨hp,hs,h⟩
    exact ⟨hp,hs,fun B hB => (separates_iff B).mpr (h _ ((stable_iff p B).mp hB))⟩

structure CutPresentation (X : Type) [TopologicalSpace X] where
  source : Type
  topology : TopologicalSpace source
  regular : @RegularSpace source topology
  localCompact : @LocallyCompactSpace source topology
  hausdorff : @T2Space source topology
  map : source → X
  good : @QCut X source _ topology map

theorem P81_cut_book : isTopology X ℝ = Natural (Concrete X ℝ) ↔
    Nonempty (CutPresentation X) := by
  rw [P81_book]
  constructor
  · rintro ⟨P⟩
    letI : TopologicalSpace P.source := P.topology
    exact ⟨⟨P.source,P.topology,P.regular,P.localCompact,P.hausdorff,P.map,
      (QCut_iff_QRect P.map).mpr P.good⟩⟩
  · rintro ⟨P⟩
    letI : TopologicalSpace P.source := P.topology
    exact ⟨⟨P.source,P.topology,P.regular,P.localCompact,P.hausdorff,P.map,
      (QCut_iff_QRect P.map).mp P.good⟩⟩

#print axioms cut_extensional
#print axioms pullback_injective
#print axioms source_cut_injective
#print axioms rational_interval_inside
#print axioms patch_inter
#print axioms cutStep_iff_patchStep
#print axioms stable_iff
#print axioms rangeExpr_open
#print axioms cutExpr_eq
#print axioms rational_range_refine
#print axioms cutPass_packet
#print axioms refine_packet
#print axioms separates_iff
#print axioms QCut_iff_QRect
#print axioms P81_cut_book


omit [TopologicalSpace L] [TopologicalSpace X] in
theorem preimage_inter_replay (p : L → X) (U V : Set X) :
    p ⁻¹' (U ∩ V) = p ⁻¹' U ∩ p ⁻¹' V :=
  Set.preimage_inter

theorem no_split_label :
    (∀ i : Bool, ∃ g ∈ (univ : Set Bool), g ∈ ({i} : Set Bool)) ∧
    ¬ FIP (univ : Set Bool) (fun i : Bool => ({i} : Set Bool)) := by
  refine ⟨fun i => ⟨i,mem_univ _,mem_singleton i⟩,?_⟩
  intro h
  obtain ⟨g,_,hg⟩ := h [true,false]
  have ht : g = true := mem_singleton_iff.mp (hg true (by simp))
  have hf : g = false := mem_singleton_iff.mp (hg false (by simp))
  exact Bool.noConfusion (ht.symm.trans hf)

#print axioms preimage_inter_replay
#print axioms no_split_label
end P81CutTransport
