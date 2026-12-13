import RelationalCertificates

/-! Book-level monotone covering transfers.
The sole external mathematical input is Gruenhage (2008), Theorem 5.1.
No assertion about consistency is made here. -/
namespace LeanCompletion
open Set Topology HereditaryCompression MonotoneCompression SouslinRepair
set_option autoImplicit false
set_option warningAsError true
universe u

def FirstCountableTests (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ B : Set (Set X), B.Countable ∧
    (∀ V∈B, IsOpen V ∧ x∈V) ∧
    ∀ U : Set X, IsOpen U → x∈U → ∃ V∈B, V⊆U

def Gruenhage51 : Prop :=
  ∀ (X : Type u) [LinearOrder X] [TopologicalSpace X] [T1Space X],
    ConvexLocal X → LindelofTrace (univ : Set X) →
      FirstCountableTests X → MonotoneLindelof X

def HereditaryML (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, MonotoneLindelof S

def P10Statement : Prop :=
  ∀ (X : Type u) [LinearOrder X] [TopologicalSpace X] [T1Space X],
    ConvexLocal X → Perfect X → MonotoneLindelof X → SeparableWitness X

def P11Statement : Prop :=
  ∀ (X : Type u) [LinearOrder X] [TopologicalSpace X] [T1Space X],
    ConvexLocal X → HereditaryML X → SeparableWitness X

theorem lots_convexLocal (X : Type u) [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] : ConvexLocal X := by
  refine ⟨fun a => ⟨isOpen_Ioi,isOpen_Iio⟩,?_⟩
  intro x U hU
  have h := isOpen_iff_generate_intervals.mp hU
  clear hU
  induction h with
  | basic V hV =>
    intro hx
    rcases hV with ⟨a,rfl | rfl⟩
    · exact ⟨Ioi a,isOpen_Ioi,hx,Subset.rfl,ordConnected_Ioi⟩
    · exact ⟨Iio a,isOpen_Iio,hx,Subset.rfl,ordConnected_Iio⟩
  | univ =>
    intro hx
    exact ⟨univ,isOpen_univ,hx,Subset.rfl,ordConnected_univ⟩
  | inter V W _ _ ihV ihW =>
    intro hx
    obtain ⟨A,hA,hxA,hAV,hAc⟩ := ihV hx.1
    obtain ⟨B,hB,hxB,hBW,hBc⟩ := ihW hx.2
    exact ⟨A∩B,hA.inter hB,⟨hxA,hxB⟩,fun _ hy => ⟨hAV hy.1,hBW hy.2⟩,hAc.inter hBc⟩
  | sUnion S _ ih =>
    intro hx
    obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
    obtain ⟨A,hA,hxA,hAV,hAc⟩ := ih V hV hxV
    exact ⟨A,hA,hxA,fun y hy => mem_sUnion.mpr ⟨V,hV,hAV hy⟩,hAc⟩

theorem hereditaryML_trace {X : Type u} [TopologicalSpace X]
    (h : HereditaryML X) : ∀ S : Set X, LindelofTrace S := by
  classical
  intro S U hU hcov
  let F : Set (Set S) := (fun O : Set X => (Subtype.val : S → X) ⁻¹' O) '' U
  have hFo : ∀ V∈F, IsOpen V := by
    rintro V ⟨O,hO,rfl⟩
    exact (hU O hO).preimage continuous_subtype_val
  have hFc : ∀ x∈(univ : Set S), ∃ V∈F, x∈V := by
    intro x _
    obtain ⟨O,hO,hx⟩ := hcov x.val x.property
    exact ⟨_,⟨O,hO,rfl⟩,hx⟩
  obtain ⟨W,hW,hWc,hWcov⟩ := monotone_lindelof_trace (h S) F hFo hFc
  have hp (V : W) : ∃ O∈U, (Subtype.val : S → X) ⁻¹' O = V.val := hW V.property
  choose pick hpU hpEq using hp
  letI : Countable W := hWc.to_subtype
  refine ⟨range pick,?_,Set.countable_range _,?_⟩
  · rintro O ⟨V,rfl⟩
    exact hpU V
  · intro x hx
    let y : S := ⟨x,hx⟩
    obtain ⟨V,hV,hy⟩ := hWcov y (mem_univ y)
    refine ⟨pick ⟨V,hV⟩,mem_range_self _,?_⟩
    change y∈(Subtype.val : S → X) ⁻¹' pick ⟨V,hV⟩
    rw [hpEq]
    exact hy

theorem ccc_go_hereditaryML (hG : Gruenhage51.{u})
    {X : Type u} [LinearOrder X] [TopologicalSpace X] [T1Space X]
    [RegularSpace X] (hGO : ConvexLocal X) (hc : ConePruning.CCC X) :
    HereditaryML X := by
  have hHL := ccc_go_hereditary hGO hc
  have hp := regular_hereditary_perfect hHL
  intro S
  have hS := OrderedCategory.convexLocal_subtype hGO S
  apply hG S hS
  · exact lindelof_image_trace_lift (Subtype.val : S → X)
      (hHL (range (Subtype.val : S → X)))
      (fun U hU => IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hU)
  · exact perfect_go_countable_base hS (perfect_embedding (Subtype.val : S → X)
      IsEmbedding.subtypeVal hp)

/-- The counterexample direction is proved for any nonseparable CCC LOTS,
without needing a compact completion or a separate Souslin-line axiom. -/
theorem P10_book (hG : Gruenhage51.{u}) :
    P10Statement.{u} ↔ SouslinLOTS.{u} := by
  constructor
  · intro hP X _ _ _ hc
    have hGO := lots_convexLocal X
    have hHL := ccc_go_hereditary hGO hc
    have hp := regular_hereditary_perfect hHL
    exact hP X hGO hp (hG X hGO (hHL univ) (perfect_go_countable_base hGO hp))
  · intro hSH X _ _ _ hGO hp hm
    exact P10_under_SH hSH hGO hp hm

theorem P11_book (hG : Gruenhage51.{u}) :
    P11Statement.{u} ↔ SouslinLOTS.{u} := by
  constructor
  · intro hP X _ _ _ hc
    have hGO := lots_convexLocal X
    exact hP X hGO (ccc_go_hereditaryML hG hGO hc)
  · intro hSH X _ _ _ hGO hm
    exact SH_lots_to_go hSH hGO (hereditary_trace_ccc (hereditaryML_trace hm))

#print axioms lots_convexLocal
#print axioms hereditaryML_trace
#print axioms ccc_go_hereditaryML
#print axioms P10_book
#print axioms P11_book
end LeanCompletion
