import TraceInterior

open Set Topology TopologicalSpace FunctionCertificates
open P76DirectObservation P76TraceInterior

namespace P76RegionalEscape
set_option autoImplicit false
set_option warningAsError true

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- A countable family of closed escape sets inside ONE closed region can
be avoided by a single clopen mask. For compact A and the canonical code
q, this says q[A] misses the closure of the union of their images. -/
def Escape (F A : Set X) : Prop :=
  ∀ D : ℕ → Set X,
    (∀ n, IsClosed (D n) ∧ D n ⊆ F ∧ Disjoint (D n) (Hull A)) →
      ∃ C : Set X, Mask A C ∧ ∀ n, Disjoint (D n) C

/-- Only the chosen region and its trace require local shrinking. -/
def TraceShrink (F A : Set X) : Prop :=
  ∀ x ∈ F ∩ Hull A, ∀ G : Set X, IsOpen G → x ∈ G →
    ∃ E : Set X, IsOpen E ∧ x ∈ E ∧ closure (E ∩ F) ⊆ G

theorem regional_escape_from_projection {B : Type*} [TopologicalSpace B]
    (q : X → B) (hq : Continuous q) (F A : Set X)
    (_hHull : Hull A = q ⁻¹' (q '' A))
    (hb : ∀ O : Set B, IsOpen O → q '' A ⊆ O →
      ∃ N : Set B, IsOpen N ∧ IsClosed N ∧ q '' A ⊆ N ∧ N ⊆ O)
    (he : ∀ D : ℕ → Set X,
      (∀ n, IsClosed (D n) ∧ D n ⊆ F ∧ Disjoint (D n) (Hull A)) →
      Disjoint (q '' A) (closure (⋃ n, q '' D n))) :
    Escape F A := by
  intro D hD
  let O : Set B := (closure (⋃ n, q '' D n))ᶜ
  have hLO : q '' A ⊆ O := fun b hb hbad =>
    Set.disjoint_left.mp (he D hD) hb hbad
  obtain ⟨N,hNo,hNc,hLN,hNO⟩ := hb O isClosed_closure.isOpen_compl hLO
  refine ⟨q ⁻¹' N,⟨hNo.preimage hq,hNc.preimage hq,?_⟩,?_⟩
  · intro x hx
    exact hLN ⟨x,hx,rfl⟩
  · intro n
    apply Set.disjoint_left.mpr
    intro x hx hN
    exact hNO hN (subset_closure (mem_iUnion.mpr ⟨n,⟨x,hx,rfl⟩⟩))

/-- Single-image avoidance plus relative countable refinement is enough. -/
theorem escape_from_two_parts (F A : Set X)
    (h1 : ∀ D : Set X, IsClosed D → D ⊆ F → Disjoint D (Hull A) →
      ∃ C : Set X, Mask A C ∧ Disjoint D C)
    (h2 : ∀ C : ℕ → Set X, (∀ n, Mask A (C n)) →
      ∃ R : Set X, Mask A R ∧ ∀ n, F ∩ R ⊆ C n) :
    Escape F A := by
  classical
  intro D hD
  have hh (n : ℕ) : ∃ C : Set X, Mask A C ∧ Disjoint (D n) C :=
    h1 _ (hD n).1 (hD n).2.1 (hD n).2.2
  choose C hC using hh
  obtain ⟨R,hR,hRC⟩ := h2 C (fun n => (hC n).1)
  refine ⟨R,hR,?_⟩
  intro n
  apply Set.disjoint_left.mpr
  intro x hx hr
  exact Set.disjoint_left.mp (hC n).2 hx (hRC n ⟨(hD n).2.1 hx,hr⟩)

theorem escape_to_two_parts (F A : Set X) (hF : IsClosed F) (h : Escape F A) :
    (∀ D : Set X, IsClosed D → D ⊆ F → Disjoint D (Hull A) →
      ∃ C : Set X, Mask A C ∧ Disjoint D C) ∧
    (∀ C : ℕ → Set X, (∀ n, Mask A (C n)) →
      ∃ R : Set X, Mask A R ∧ ∀ n, F ∩ R ⊆ C n) := by
  constructor
  · intro D hDc hDF hd
    obtain ⟨C,hC,ha⟩ := h (fun _ => D) (fun _ => ⟨hDc,hDF,hd⟩)
    exact ⟨C,hC,ha 0⟩
  · intro C hC
    obtain ⟨R,hR,hr⟩ := h (fun n => F \ C n) (by
      intro n
      refine ⟨hF.sdiff (hC n).1,diff_subset,?_⟩
      apply Set.disjoint_left.mpr
      intro x hx hs
      exact hx.2 (hs _ (hC n)))
    refine ⟨R,hR,?_⟩
    intro n x hx
    by_contra hn
    exact Set.disjoint_left.mp (hr n) ⟨hx.1,hn⟩ hx.2

/-- Regularity is needed only for shrinking near a trace. -/
theorem trace_shrink_regular [RegularSpace X] (F A : Set X) :
    TraceShrink F A := by
  intro x _ G hG hxG
  obtain ⟨E,hE,hcl⟩ := (hasBasis_opens_closure x).mem_iff.mp (hG.mem_nhds hxG)
  exact ⟨E,hE.2,hE.1,(closure_mono inter_subset_left).trans hcl⟩

def running (E : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | n+1 => running E n ∪ E n

omit [TopologicalSpace X] in
theorem running_mono (E : ℕ → Set X) : Monotone (running E) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

omit [TopologicalSpace X] in
theorem running_contains (E : ℕ → Set X) (n : ℕ) : E n ⊆ running E (n+1) :=
  subset_union_right

theorem running_open (E : ℕ → Set X) (hE : ∀ n, IsOpen (E n)) :
    ∀ n, IsOpen (running E n) := by
  intro n
  induction n with
  | zero => exact isOpen_empty
  | succ n ih => exact ih.union (hE n)

/-- The simultaneous escape condition replaces the global P-space hypothesis
in uniform_thinning. It controls ONE common mask, only on F. -/
theorem regional_thinning (H : Set (Set X)) (hH : CompactFamily H)
    (F A W : Set X) (hF : IsClosed F) (he : Escape F A)
    (hW : W ∈ Robust H A) (hWF : closure W ⊆ F)
    (E : ℕ → Set X) (hE : ∀ n, IsOpen (E n))
    (hcov : closure W ∩ Hull A ⊆ ⋃ n, E n) :
    ∃ n, W ∩ running E n ∈ Robust H A := by
  classical
  by_contra hn
  let V : ℕ → Set X := fun n => W ∩ running E n
  have hVo (n : ℕ) : IsOpen (V n) := hW.1.inter (running_open E hE n)
  have hbad (n : ℕ) : ∃ C : Set X, Mask A C ∧ V n ∩ C ∉ H := by
    by_contra h
    apply hn
    refine ⟨n,hVo n,?_⟩
    intro C hC
    by_contra hmem
    exact h ⟨C,hC,hmem⟩
  choose C hC using hbad
  let D : ℕ → Set X
    | 0 => closure W \ ⋃ n, E n
    | n+1 => F \ C n
  have hD (n : ℕ) : IsClosed (D n) ∧ D n ⊆ F ∧ Disjoint (D n) (Hull A) := by
    cases n with
    | zero =>
      refine ⟨isClosed_closure.sdiff (isOpen_iUnion hE),
        diff_subset.trans hWF,Set.disjoint_left.mpr ?_⟩
      intro x hx hs
      exact hx.2 (hcov ⟨hx.1,hs⟩)
    | succ n =>
      refine ⟨hF.sdiff (hC n).1.1,diff_subset,Set.disjoint_left.mpr ?_⟩
      intro x hx hs
      exact hx.2 (hs _ (hC n).1)
  obtain ⟨R,hR,hDR⟩ := he D hD
  have hRC (n : ℕ) : W ∩ R ⊆ C n := by
    intro x hx
    by_contra h
    exact Set.disjoint_left.mp (hDR (n+1)) ⟨hWF (subset_closure hx.1),h⟩ hx.2
  let T : ℕ → Set X := fun n => V n ∩ R
  have hTo (n : ℕ) : IsOpen (T n) := (hVo n).inter hR.1
  have hUnion : ⋃₀ (range T) = W ∩ R := by
    ext x
    constructor
    · rintro ⟨P,⟨n,rfl⟩,hx⟩
      exact ⟨hx.1.1,hx.2⟩
    · intro hx
      have hxE : x ∈ ⋃ n, E n := by
        by_contra h
        exact Set.disjoint_left.mp (hDR 0) ⟨subset_closure hx.1,h⟩ hx.2
      obtain ⟨n,hn'⟩ := mem_iUnion.mp hxE
      exact mem_sUnion.mpr ⟨T (n+1),⟨n+1,rfl⟩,⟨hx.1,running_contains E n hn'⟩,hx.2⟩
  obtain ⟨K,hK,hKH⟩ := hH.2.2 (range T)
    (by rintro P ⟨n,rfl⟩; exact hTo n) (hUnion.symm ▸ hW.2 R hR)
  have hrep (P : K) : ∃ n : ℕ, T n = P.val := hK P.val P.property
  choose r hr using hrep
  let n : ℕ := K.attach.sup r
  have hsub : ⋃₀ (↑K : Set (Set X)) ⊆ V n ∩ C n := by
    intro x hx
    obtain ⟨P,hP,hxP⟩ := mem_sUnion.mp hx
    let p : K := ⟨P,hP⟩
    have hxp : x ∈ T (r p) := by rw [hr p]; exact hxP
    have hle : r p ≤ n := Finset.le_sup (f := r) (Finset.mem_attach K p)
    exact ⟨⟨hxp.1.1,running_mono E hle hxp.1.2⟩,hRC n ⟨hxp.1.1,hxp.2⟩⟩
  exact (hC n).2 (hH.2.1 _ hKH _ ((hVo n).inter (hC n).1.1) hsub)

/-- A fixed closed region permits robust opens to be shrunk inside the
variable Scott neighbourhood. No compact carrier is required. -/
def RegionalCore (H : Set (Set X)) (F A : Set X) : Set (Set X) :=
  {G | IsOpen G ∧ ∃ W : Set X, W ∈ Robust H A ∧ closure W ⊆ F ∧ closure W ⊆ G}

theorem regionalCore_le (H : Set (Set X)) (hH : CompactFamily H) (F A : Set X) :
    RegionalCore H F A ⊆ Robust H A := by
  intro G hG
  obtain ⟨hGo,W,hW,_,hWG⟩ := hG
  refine ⟨hGo,?_⟩
  intro C hC
  exact hH.2.1 _ (hW.2 C hC) _ (hGo.inter hC.1)
    (fun x hx => ⟨hWG (subset_closure hx.1),hx.2⟩)

/-- The decisive new Scott-neighbourhood construction. Lindelöfness is
used only on the closed trace of F, never as a substitute for consonance. -/
theorem regionalCore_compact (H : Set (Set X)) (hH : CompactFamily H)
    (F A : Set X) (hF : IsClosed F) (he : Escape F A)
    (hL : IsLindelof (F ∩ Hull A)) (hs : TraceShrink F A) :
    CompactFamily (RegionalCore H F A) := by
  classical
  refine ⟨fun G hG => hG.1,?_,?_⟩
  · intro G hG V hVo hGV
    obtain ⟨_,W,hW,hWF,hWG⟩ := hG
    exact ⟨hVo,W,hW,hWF,hWG.trans hGV⟩
  · intro C hC hUC
    obtain ⟨_,W,hW,hWF,hWU⟩ := hUC
    let P := {p : Set X × Set X | IsOpen p.1 ∧
      p.2 ∈ insert (∅ : Set X) C ∧ closure (p.1 ∩ F) ⊆ p.2}
    haveI : Nonempty P := ⟨⟨(∅,∅),isOpen_empty,Set.mem_insert _ _,by simp⟩⟩
    have hPcov : closure W ∩ Hull A ⊆ ⋃ p : P, p.val.1 := by
      intro x hx
      obtain ⟨G,hGC,hxG⟩ := mem_sUnion.mp (hWU hx.1)
      obtain ⟨E,hE,hxE,hcl⟩ := hs x ⟨hWF hx.1,hx.2⟩ G (hC G hGC) hxG
      exact mem_iUnion.mpr ⟨⟨(E,G),hE,Set.mem_insert_of_mem _ hGC,hcl⟩,hxE⟩
    have hLW : IsLindelof (closure W ∩ Hull A) :=
      hL.of_isClosed_subset (isClosed_closure.inter (hull_closed A))
        (fun x hx => ⟨hWF hx.1,hx.2⟩)
    obtain ⟨e,hecov⟩ := hLW.indexed_countable_subcover (fun p : P => p.val.1)
      (fun p => p.property.1) hPcov
    let E : ℕ → Set X := fun n => (e n).val.1
    obtain ⟨n,hn⟩ := regional_thinning H hH F A W hF he hW hWF E
      (fun n => (e n).property.1) hecov
    have hfin (n : ℕ) : ∃ T : Finset (Set X), (∀ G ∈ T, G ∈ C) ∧
        closure (W ∩ running E n) ⊆ ⋃₀ (↑T : Set (Set X)) := by
      induction n with
      | zero => exact ⟨∅,by simp,by simp [running]⟩
      | succ n ih =>
        obtain ⟨T,hT,hsub⟩ := ih
        let G := (e n).val.2
        have hcl : closure (W ∩ E n) ⊆ G := by
          apply Subset.trans (closure_mono ?_) (e n).property.2.2
          intro x hx
          exact ⟨hx.2,hWF (subset_closure hx.1)⟩
        have hsplit : closure (W ∩ running E (n+1)) =
            closure (W ∩ running E n) ∪ closure (W ∩ E n) := by
          rw [running,inter_union_distrib_left,closure_union]
        rcases Set.mem_insert_iff.mp (e n).property.2.1 with hg | hg
        · change G = ∅ at hg
          refine ⟨T,hT,?_⟩
          rw [hsplit]
          exact union_subset hsub (hcl.trans (by rw [hg]; exact empty_subset _))
        · change G ∈ C at hg
          refine ⟨insert G T,fun V hV => ?_,?_⟩
          · rcases Finset.mem_insert.mp hV with rfl | hV
            · exact hg
            · exact hT V hV
          · rw [hsplit,Finset.coe_insert,sUnion_insert]
            exact union_subset (hsub.trans subset_union_right) (hcl.trans subset_union_left)
    obtain ⟨T,hTC,hclT⟩ := hfin n
    refine ⟨T,hTC,isOpen_sUnion (fun G hG => hC G (hTC G hG)),W ∩ running E n,hn,?_,hclT⟩
    exact (closure_mono inter_subset_left).trans hWF

theorem regional_activation (H : Set (Set X)) (hH : CompactFamily H)
    (F A W U : Set X) (hF : IsClosed F) (he : Escape F A)
    (hL : IsLindelof (F ∩ Hull A)) (hs : TraceShrink F A)
    (hU : IsOpen U) (hW : W ∈ Robust H A) (hWF : closure W ⊆ F)
    (hWU : closure W ⊆ U) :
    U ∈ Core H A :=
  ⟨RegionalCore H F A,regionalCore_compact H hH F A hF he hL hs,
    regionalCore_le H hH F A, hU,W,hW,hWF,hWU⟩

/-- Compact anchors may be enlarged AFTER the closed region has been chosen.
All hypotheses concern only geometric regions, not Scott tests. -/
def CofinalEscape (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsClosed F → ∀ A0 : Set X, IsCompact A0 →
    ∃ A : Set X, IsCompact A ∧ A0 ⊆ A ∧
      Escape F A ∧ IsLindelof (F ∩ Hull A)

theorem shrink_test [RegularSpace X] (H : Set (Set X)) (hH : CompactFamily H)
    (U : Set X) (hU : U ∈ H) :
    ∃ W : Set X, W ∈ H ∧ closure W ⊆ U := by
  classical
  let C : Set (Set X) := {V | IsOpen V ∧ closure V ⊆ U}
  have hUnion : ⋃₀ C = U := by
    ext x
    constructor
    · rintro ⟨V,hV,hx⟩
      exact hV.2 (subset_closure hx)
    · intro hx
      obtain ⟨V,hV,hcl⟩ := (hasBasis_opens_closure x).mem_iff.mp
        ((hH.1 U hU).mem_nhds hx)
      exact mem_sUnion.mpr ⟨V,⟨hV.2,hcl⟩,hV.1⟩
  obtain ⟨T,hTC,hTH⟩ := hH.2.2 C (fun _ h => h.1) (hUnion.symm ▸ hU)
  refine ⟨⋃₀ (↑T : Set (Set X)),hTH,?_⟩
  clear hTH
  induction T using Finset.induction_on with
  | empty => simp
  | @insert V T hVT ih =>
    rw [Finset.coe_insert,sUnion_insert,closure_union]
    exact union_subset (hTC V (Finset.mem_insert_self _ _)).2
      (ih (fun G hG => hTC G (Finset.mem_insert_of_mem hG)))

theorem cofinal_activation [RegularSpace X] (hc : CofinalEscape X)
    (ht : ConstantClopenTests X) (H : Set (Set X)) (hH : CompactFamily H)
    (U : Set X) (hU : U ∈ H) :
    ∃ A : Set X, IsCompact A ∧ U ∈ Core H A := by
  obtain ⟨W,hWH,hWU⟩ := shrink_test H hH U hU
  obtain ⟨A0,hA0,hobs⟩ := ht H hH W hWH
  obtain ⟨A,hA,hsub,he,hL⟩ := hc (closure W) isClosed_closure A0 hA0
  have hw : W ∈ Robust H A :=
    ⟨hH.1 W hWH,fun C hC => hobs C hC.1 hC.2.1 (hsub.trans hC.2.2)⟩
  exact ⟨A,hA,regional_activation H hH (closure W) A W U isClosed_closure he hL
    (trace_shrink_regular _ _) (hH.1 U hU) hw subset_rfl hWU⟩

theorem regional_detector [RegularSpace X] (hc : CofinalEscape X)
    (hT : TraceConsonant X) (p r : Z) (D : Set Z)
    (hD : IsOpen D) (hp : p ∈ D) (hr : r ∉ D) :
    coTopology X Z = isTopology X Z ↔ Consonant X := by
  constructor
  · intro hz H hH U hU
    have ht : ConstantClopenTests X :=
      fun J hJ V hV => constant_clopen_test J hJ V hV p r D hD hp hr hz
    obtain ⟨A,hA,hcore⟩ := cofinal_activation hc ht H hH U hU
    exact trace_recover H hH A U hcore (hT A hA)
  · exact consonance_all_targets

#print axioms regional_escape_from_projection
#print axioms escape_from_two_parts
#print axioms escape_to_two_parts
#print axioms trace_shrink_regular
#print axioms running_mono
#print axioms running_contains
#print axioms running_open
#print axioms regional_thinning
#print axioms regionalCore_le
#print axioms regionalCore_compact
#print axioms regional_activation
#print axioms shrink_test
#print axioms cofinal_activation
#print axioms regional_detector

end P76RegionalEscape
