import P53RectangularClosure
import RelationalCertificates

namespace P81Rect
open Set Topology TopologicalSpace
open TestSpaceCertificates DirectSplitting FunctionCertificates

variable {X L : Type} [TopologicalSpace X] [TopologicalSpace L]

def SourceRect (p : L → X) (E : Set L) (W : Set ℝ) : Set C(X,ℝ) :=
  {g | ∀ l ∈ E, g (p l) ∈ W}

omit [TopologicalSpace L] in
theorem source_rect_eq (p : L → X) (hs : Function.Surjective p) (V : Set X)
    (W : Set ℝ) : SourceRect p (p ⁻¹' V) W = Rect X ℝ V W := by
  ext g
  constructor
  · intro h x hx
    obtain ⟨l,rfl⟩ := hs x
    exact h l hx
  · intro h l hl
    exact h (p l) hl

def PatchOpen (p : L → X) (V : Set X) : Prop :=
  IsOpen V ∧ IsOpen (p ⁻¹' V) ∧ IsClosed (p ⁻¹' V)

def PatchStep (p : L → X) (B : Set C(X,ℝ)) : Set C(X,ℝ) :=
  {f | ∃ V : (Concrete X ℝ).Test f → Set X,
    (∀ i, PatchOpen p (V i) ∧ i.1.1 ∈ V i ∧
      f ∈ SourceRect p (p ⁻¹' V i) i.1.2) ∧
    FIP B (fun i => SourceRect p (p ⁻¹' V i) i.1.2)}

theorem patch_step_mono (p : L → X) : Monotone (PatchStep p) := by
  intro B A h f hf
  obtain ⟨V,hV,hF⟩ := hf
  exact ⟨V,hV,fun l => by
    obtain ⟨g,hg,hgF⟩ := hF l
    exact ⟨g,h hg,hgF⟩⟩

theorem patch_step_sound (p : L → X) (hs : Function.Surjective p)
    (B : Set C(X,ℝ)) : PatchStep p B ⊆ D (Concrete X ℝ) B := by
  intro f hf
  obtain ⟨V,hV,hF⟩ := hf
  refine ⟨fun i => Rect X ℝ (V i) i.1.2,?_,?_⟩
  · intro i
    refine ⟨⟨V i,(hV i).1.1,(hV i).2.1,rfl⟩,?_⟩
    change f ∈ Rect X ℝ (V i) i.1.2
    rw [← source_rect_eq p hs]
    exact (hV i).2.2
  · intro l
    obtain ⟨g,hg,hgF⟩ := hF l
    refine ⟨g,hg,?_⟩
    intro i hi
    change g ∈ Rect X ℝ (V i) i.1.2
    rw [← source_rect_eq p hs]
    exact hgF i hi

theorem patch_step_complete (p : L → X) (hs : Function.Surjective p)
    (hl : ∀ V : Set X, IsOpen V → PatchOpen p V)
    (B : Set C(X,ℝ)) : D (Concrete X ℝ) B ⊆ PatchStep p B := by
  classical
  intro f hf
  obtain ⟨R,hR,hF⟩ := hf
  choose V hV hx he using fun i => (hR i).1
  have heq (i : (Concrete X ℝ).Test f) :
      SourceRect p (p ⁻¹' V i) i.1.2 = R i :=
    (source_rect_eq p hs _ _).trans (he i).symm
  refine ⟨V,?_,?_⟩
  · intro i
    exact ⟨hl _ (hV i),hx i,(heq i).symm ▸ (hR i).2⟩
  · intro l
    obtain ⟨g,hg,hgF⟩ := hF l
    refine ⟨g,hg,?_⟩
    intro i hi
    change g ∈ SourceRect p (p ⁻¹' V i) i.1.2
    rw [heq i]
    exact hgF i hi

theorem patch_step_discrete (p : L → X) [DiscreteTopology L]
    (hs : Function.Surjective p) (B : Set C(X,ℝ)) :
    PatchStep p B = D (Concrete X ℝ) B :=
  Subset.antisymm (patch_step_sound p hs B)
    (patch_step_complete p hs (fun _ hV => ⟨hV,isOpen_discrete _,isClosed_discrete _⟩) B)

theorem patch_saturation_sound (p : L → X) (hs : Function.Surjective p)
    (B : Set C(X,ℝ)) :
    Sat (PatchStep p) B ⊆ Sat (D (Concrete X ℝ)) B := by
  apply sat_least _ (sat_contains _ B)
  have hm : Monotone (D (Concrete X ℝ)) := by
    intro A C h
    rw [← universal_step_eq_D (Concrete X ℝ) A,← universal_step_eq_D (Concrete X ℝ) C]
    exact step_mono _ _ h
  exact (patch_step_sound p hs _).trans (sat_prefixed _ hm B)

abbrev Packet (X : Type) := Finset (Set (Set X) × Set ℝ)

def Pass (f : C(X,ℝ)) (F : Packet X) : Prop :=
  ∀ t ∈ F, f ⁻¹' t.2 ∈ t.1

def ObserverPacket (F : Packet X) : Prop :=
  ∀ t ∈ F, CompactFamily t.1 ∧ IsOpen t.2

def ScottSeparates (B : Set C(X,ℝ)) : Prop :=
  ∀ f ∉ B, ∃ F : Packet X, ObserverPacket F ∧ Pass f F ∧
    ∀ g : C(X,ℝ), Pass g F → g ∉ B

def QRect (p : L → X) : Prop :=
  Continuous p ∧ Function.Surjective p ∧
    ∀ B : Set C(X,ℝ), PatchStep p B ⊆ B → ScottSeparates B

theorem isbell_open_certificate (A : Set C(X,ℝ))
    (hA : (isTopology X ℝ).IsOpen A) (f : C(X,ℝ)) (hf : f∈A) :
    ∃ F : Packet X, ObserverPacket F ∧ Pass f F ∧
      ∀ g : C(X,ℝ), Pass g F → g ∈ A := by
  classical
  change GenerateOpen (isSubbase X ℝ) A at hA
  induction hA with
  | basic A h =>
    obtain ⟨H,W,hH,hW,rfl⟩ := h
    refine ⟨{(H,W)},?_,?_,?_⟩
    · intro t ht
      rcases Finset.mem_singleton.mp ht with rfl
      exact ⟨hH,hW⟩
    · intro t ht
      rcases Finset.mem_singleton.mp ht with rfl
      exact hf
    · intro g hg
      exact hg (H,W) (Finset.mem_singleton_self _)
  | univ => exact ⟨∅,by intro t ht; simp at ht,by intro t ht; simp at ht,fun _ _ => mem_univ _⟩
  | inter U V hU hV ihU ihV =>
    obtain ⟨F,hF,hfF,hsubF⟩ := ihU hf.1
    obtain ⟨G,hG,hfG,hsubG⟩ := ihV hf.2
    refine ⟨F∪G,?_,?_,?_⟩
    · intro t ht
      exact (Finset.mem_union.mp ht).elim (hF t) (hG t)
    · intro t ht
      exact (Finset.mem_union.mp ht).elim (hfF t) (hfG t)
    · intro g hg
      exact ⟨hsubF g (fun t ht => hg t (Finset.mem_union.mpr (Or.inl ht))),
        hsubG g (fun t ht => hg t (Finset.mem_union.mpr (Or.inr ht)))⟩
  | sUnion S hS ih =>
    obtain ⟨U,hUS,hfU⟩ := mem_sUnion.mp hf
    obtain ⟨F,hF,hfF,hsub⟩ := ih U hUS hfU
    exact ⟨F,hF,hfF,fun g hg => mem_sUnion.mpr ⟨U,hUS,hsub g hg⟩⟩

theorem isbell_open_iff_separates (B : Set C(X,ℝ)) :
    (isTopology X ℝ).IsOpen Bᶜ ↔ ScottSeparates B := by
  classical
  constructor
  · intro h f hf
    exact isbell_open_certificate _ h f hf
  · intro h
    letI : TopologicalSpace C(X,ℝ) := isTopology X ℝ
    change IsOpen Bᶜ
    apply isOpen_iff_mem_nhds.mpr
    intro f hf
    obtain ⟨F,hF,hfF,hsep⟩ := h f hf
    let V : Set C(X,ℝ) := ⋂ t : F, isTest t.val.1 t.val.2
    have hV : IsOpen V := isOpen_iInter_of_finite (fun t : F =>
      isOpen_generateFrom_of_mem ⟨t.val.1,t.val.2,(hF t.val t.property).1,
        (hF t.val t.property).2,rfl⟩)
    have hfV : f∈V := mem_iInter.mpr (fun t : F => hfF t.val t.property)
    apply Filter.mem_of_superset (hV.mem_nhds hfV)
    intro g hg
    exact hsep g (fun t ht => mem_iInter.mp hg ⟨t,ht⟩)

theorem natural_le_isbell : Natural (Concrete X ℝ) ≤ isTopology X ℝ := by
  have hbook : BookSplits X ℝ (univ : Set (Labelled C(X,ℝ))) (isTopology X ℝ) := by
    intro s _ hs
    letI : TopologicalSpace s.carrier := s.topology
    exact FunctionCertificates.Concordance.isbell_splitting (X:=X) (Y:=ℝ) s.carrier s.label hs
  intro U hU
  exact (DirectSplitting.open_test (Concrete X ℝ) U).mpr
    ((DirectSplitting.P53_greatest X ℝ _).mp hbook U hU)

theorem concordance_of_qrect (p : L → X) (h : QRect p) :
    isTopology X ℝ = Natural (Concrete X ℝ) := by
  apply le_antisymm _ natural_le_isbell
  intro U hU
  have hB : D (Concrete X ℝ) Uᶜ ⊆ Uᶜ := (closed_test (Concrete X ℝ) Uᶜ).mp
    (by simpa only [compl_compl] using hU)
  have hS := h.2.2 Uᶜ ((patch_step_sound p h.2.1 _).trans hB)
  have hO := (isbell_open_iff_separates Uᶜ).mpr hS
  simpa only [compl_compl] using hO

theorem qrect_of_discrete (p : L → X) [DiscreteTopology L]
    (hs : Function.Surjective p) (h : isTopology X ℝ = Natural (Concrete X ℝ)) :
    QRect p := by
  refine ⟨continuous_of_discreteTopology,hs,?_⟩
  intro B hB
  rw [patch_step_discrete p hs] at hB
  apply (isbell_open_iff_separates B).mp
  rw [h]
  exact (closed_test (Concrete X ℝ) B).mpr hB

structure Labels (X : Type) where
  val : X

instance : TopologicalSpace (Labels X) := ⊥
instance : DiscreteTopology (Labels X) := ⟨rfl⟩

structure Presentation (X : Type) [TopologicalSpace X] where
  source : Type
  topology : TopologicalSpace source
  regular : @RegularSpace source topology
  localCompact : @LocallyCompactSpace source topology
  hausdorff : @T2Space source topology
  map : source → X
  good : @QRect X source _ topology map

theorem P81_book : isTopology X ℝ = Natural (Concrete X ℝ) ↔
    Nonempty (Presentation X) := by
  constructor
  · intro h
    have hs : Function.Surjective (Labels.val : Labels X → X) := fun x => ⟨⟨x⟩,rfl⟩
    exact ⟨⟨Labels X,inferInstance,inferInstance,inferInstance,inferInstance,Labels.val,
      qrect_of_discrete _ hs h⟩⟩
  · rintro ⟨P⟩
    letI : TopologicalSpace P.source := P.topology
    exact concordance_of_qrect P.map P.good

-- Independently checked terms for rectangle transport and reflection subgoals.
theorem joint_pullback {P : Type} [TopologicalSpace P] (p : L → X)
    (hp : Continuous p) (F : P × X → ℝ) (hF : Continuous F) :
    Continuous (fun z : P × L => F (z.1,p z.2)) :=
  hF.comp (continuous_fst.prodMk (hp.comp continuous_snd))

omit [TopologicalSpace L] in
theorem closed_image_hull {A B : Set X} (h : A ⊆ B) (hB : IsClosed B) :
    closure A ⊆ B := closure_minimal h hB

omit [TopologicalSpace X] [TopologicalSpace L] in
theorem same_label_combine {M I : Type} (B : Set M) (r : I → Set M)
    (h : FIP B r) (a b : I) : ∃ g ∈ B, g ∈ r a ∧ g ∈ r b := by
  obtain ⟨g,hg,hgr⟩ := h [a,b]
  exact ⟨g,hg,hgr a (by simp),hgr b (by simp)⟩

omit [TopologicalSpace L] in
theorem closure_monotone {A B : Set X} (h : A ⊆ B) :
    closure A ⊆ closure B := closure_mono h

theorem rectangle_open {U : Set L} {V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (U ×ˢ V) := hU.prod hV

theorem joint_product {P : Type} [TopologicalSpace P] (p : L → X)
    (hp : Continuous p) : Continuous (fun z : P × L => (z.1,p z.2)) :=
  continuous_fst.prodMk (hp.comp continuous_snd)

#print axioms closure_monotone
#print axioms rectangle_open
#print axioms joint_product
#print axioms source_rect_eq
#print axioms patch_step_mono
#print axioms patch_step_sound
#print axioms patch_step_complete
#print axioms patch_step_discrete
#print axioms patch_saturation_sound
#print axioms isbell_open_certificate
#print axioms isbell_open_iff_separates
#print axioms natural_le_isbell
#print axioms concordance_of_qrect
#print axioms qrect_of_discrete
#print axioms P81_book
#print axioms joint_pullback
#print axioms closed_image_hull
#print axioms same_label_combine
end P81Rect
