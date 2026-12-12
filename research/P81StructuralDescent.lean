import P81RectangleTransfers

namespace P81Descent
open Set Topology TopologicalSpace FunctionCertificates
open FunctionCertificates.Concordance

variable {L X : Type} [TopologicalSpace L] [TopologicalSpace X]

def precomp (p : C(L,X)) (f : C(X,ℝ)) : C(L,ℝ) := f.comp p

def LiftedTopology (p : C(L,X)) : TopologicalSpace C(X,ℝ) :=
  (coTopology L ℝ).induced (precomp p)

def AllDescent (p : C(L,X)) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] (g : P → C(X,ℝ)),
    Continuous (fun z : P × L => g z.1 (p z.2)) →
      Continuous (fun z : P × X => g z.1 z.2)

theorem precomp_co_cont (p : C(L,X)) :
    @Continuous C(X,ℝ) C(L,ℝ) (coTopology X ℝ) (coTopology L ℝ) (precomp p) := by
  letI : TopologicalSpace C(X,ℝ) := coTopology X ℝ
  change @Continuous C(X,ℝ) C(L,ℝ) _ (generateFrom (coSubbase L ℝ)) (precomp p)
  apply continuous_generateFrom_iff.mpr
  rintro A ⟨K,W,hK,hW,rfl⟩
  have he : precomp p ⁻¹' coTest K W = coTest (p '' K) W := by
    ext f
    constructor
    · intro h y hy
      obtain ⟨l,hl,rfl⟩ := hy
      exact h hl
    · intro h l hl
      exact h ⟨l,hl,rfl⟩
  rw [he]
  exact isOpen_generateFrom_of_mem ⟨p '' K,W,hK.image p.continuous,hW,rfl⟩

theorem lifted_co_le (p : C(L,X)) : coTopology X ℝ ≤ LiftedTopology p :=
  continuous_iff_le_induced.mp (precomp_co_cont p)

theorem lifted_eval_source [LocallyCompactSpace L] (p : C(L,X)) :
    @Continuous (C(X,ℝ) × L) ℝ
      (@instTopologicalSpaceProd _ _ (LiftedTopology p) inferInstance)
      inferInstance (fun z => z.1 (p z.2)) := by
  letI : TopologicalSpace C(X,ℝ) := LiftedTopology p
  letI : TopologicalSpace C(L,ℝ) := coTopology L ℝ
  have hc : Continuous (precomp p) := continuous_induced_dom
  have hprod : Continuous (fun z : C(X,ℝ) × L => (precomp p z.1,z.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  exact (lc_co_eval (X:=L) (Y:=ℝ)).comp hprod

theorem descent_eval [LocallyCompactSpace L] (p : C(L,X)) (h : AllDescent p) :
    @Continuous (C(X,ℝ) × X) ℝ
      (@instTopologicalSpaceProd _ _ (LiftedTopology p) inferInstance)
      inferInstance (fun z => z.1 z.2) := by
  letI : TopologicalSpace C(X,ℝ) := LiftedTopology p
  exact h C(X,ℝ) id (lifted_eval_source p)

theorem descent_forces_consonance [LocallyCompactSpace L] (p : C(L,X))
    (h : AllDescent p) : coTopology X ℝ = isTopology X ℝ := by
  have h1 : splitTopology X ℝ ≤ isTopology X ℝ := split_finest _ isbell_splitting
  have h2 : isTopology X ℝ ≤ coTopology X ℝ := is_finer_co
  have h3 : coTopology X ℝ ≤ splitTopology X ℝ :=
    (lifted_co_le p).trans (split_le_conjoining _ (descent_eval p h))
  exact le_antisymm (h3.trans h1) h2

theorem descent_forces_concordance [LocallyCompactSpace L] (p : C(L,X))
    (h : AllDescent p) : Concordant X ℝ := by
  have h1 : splitTopology X ℝ ≤ isTopology X ℝ := split_finest _ isbell_splitting
  have h3 : coTopology X ℝ ≤ splitTopology X ℝ :=
    (lifted_co_le p).trans (split_le_conjoining _ (descent_eval p h))
  exact le_antisymm (is_finer_co.trans h3) h1

def FiniteClosedFiber (p : L → X) : Prop :=
  ∀ y : X, ∀ U : L → Set L,
    (∀ l, p l = y → IsOpen (U l) ∧ l ∈ U l) →
    ∃ F : Finset L, (∀ l ∈ F, p l = y) ∧
      y ∈ interior (⋃ l ∈ F, closure (p '' U l))

theorem finiteClosedFiber_forces_localCompact [LocallyCompactSpace L] [T2Space X]
    (p : C(L,X)) (h : FiniteClosedFiber p) : LocallyCompactSpace X := by
  classical
  constructor
  intro y N hN
  obtain ⟨W,hWN,hWo,hyW⟩ := mem_nhds_iff.mp hN
  have hK (l : L) (hl : p l = y) :
      ∃ K : Set L, IsCompact K ∧ l ∈ interior K ∧ K ⊆ p ⁻¹' W :=
    exists_compact_subset (hWo.preimage p.continuous) (by change p l ∈ W; rwa [hl])
  let K : L → Set L := fun l => if hl : p l = y then Classical.choose (hK l hl) else ∅
  have hk (l : L) (hl : p l = y) :
      IsCompact (K l) ∧ l ∈ interior (K l) ∧ K l ⊆ p ⁻¹' W := by
    simp only [K,dif_pos hl]
    exact Classical.choose_spec (hK l hl)
  obtain ⟨F,hF,hyF⟩ := h y (fun l => interior (K l))
    (fun l hl => ⟨isOpen_interior,(hk l hl).2.1⟩)
  let C : Set X := ⋃ l ∈ F, p '' K l
  have hc : IsCompact C := F.isCompact_biUnion
    (fun l hl => (hk l (hF l hl)).1.image p.continuous)
  have hsub : (⋃ l ∈ F, closure (p '' interior (K l))) ⊆ C := by
    intro z hz
    obtain ⟨l,hl⟩ := mem_iUnion.mp hz
    obtain ⟨hlF,hzcl⟩ := mem_iUnion.mp hl
    have hclosed : IsClosed (p '' K l) := ((hk l (hF l hlF)).1.image p.continuous).isClosed
    exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr
      ⟨hlF,closure_minimal (image_mono interior_subset) hclosed hzcl⟩⟩
  refine ⟨C,Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hyF) hsub,?_,hc⟩
  intro z hz
  obtain ⟨l,hl⟩ := mem_iUnion.mp hz
  obtain ⟨hlF,⟨a,ha,rfl⟩⟩ := mem_iUnion.mp hl
  exact hWN ((hk l (hF l hlF)).2.2 ha)

#print axioms precomp_co_cont
#print axioms lifted_co_le
#print axioms lifted_eval_source
#print axioms descent_eval
#print axioms descent_forces_consonance
#print axioms descent_forces_concordance
#print axioms finiteClosedFiber_forces_localCompact

omit [TopologicalSpace L] in
theorem initial_products_consonance {I : Type} {S : I → Type}
    [∀ i, TopologicalSpace (S i)] (p : ∀ i, C(S i,X))
    (h : isTopology X ℝ = ⨅ i, LiftedTopology (p i)) :
    coTopology X ℝ = isTopology X ℝ := by
  apply le_antisymm _ is_finer_co
  rw [h]
  exact le_iInf (fun i => lifted_co_le (p i))

theorem closed_image_replay (p : C(L,X)) [T2Space X] {K : Set L}
    (hK : IsCompact K) : IsClosed (p '' K) :=
  (hK.image p.continuous).isClosed

omit [TopologicalSpace L] in
theorem closure_image_replay (p : L → X) {U K : Set L}
    (h : U ⊆ K) (hK : IsClosed (p '' K)) : closure (p '' U) ⊆ p '' K :=
  closure_minimal (image_mono h) hK

theorem descent_counter_family [LocallyCompactSpace L] (p : C(L,X))
    (h : coTopology X ℝ ≠ isTopology X ℝ) :
    @Continuous (C(X,ℝ) × L) ℝ
      (@instTopologicalSpaceProd _ _ (LiftedTopology p) inferInstance)
      inferInstance (fun z => z.1 (p z.2)) ∧
    ¬ @Continuous (C(X,ℝ) × X) ℝ
      (@instTopologicalSpaceProd _ _ (LiftedTopology p) inferInstance)
      inferInstance (fun z => z.1 z.2) := by
  refine ⟨lifted_eval_source p,?_⟩
  intro he
  apply h
  have h3 : coTopology X ℝ ≤ splitTopology X ℝ :=
    (lifted_co_le p).trans (split_le_conjoining _ he)
  exact le_antisymm (h3.trans (split_finest _ isbell_splitting)) is_finer_co

#print axioms initial_products_consonance
#print axioms closed_image_replay
#print axioms closure_image_replay
#print axioms descent_counter_family
end P81Descent
