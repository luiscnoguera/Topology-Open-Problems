import Components

open Set Topology TopologicalSpace FunctionCertificates P76Components

namespace P76PerfectRecovery
set_option autoImplicit false
set_option warningAsError true
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem compact_preimage (q : X → Y) (hc : IsClosedMap q)
    (hf : ∀ y : Y, IsCompact (q ⁻¹' ({y} : Set Y)))
    (L : Set Y) (hL : IsCompact L) : IsCompact (q ⁻¹' L) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro I U hU hcov
  have hlocal (y : L) : ∃ F : Finset I, y.val ∈ upper q (⋃ i ∈ F, U i) := by
    have hcov' : q ⁻¹' ({y.val} : Set Y) ⊆ ⋃ i, U i := by
      intro x hx
      apply hcov
      change q x ∈ L
      have he : q x = y.val := hx
      exact he.symm ▸ y.property
    obtain ⟨F,hF⟩ := (hf y.val).elim_finite_subcover U hU hcov'
    exact ⟨F,hF⟩
  choose F hF using hlocal
  let V : L → Set Y := fun y => upper q (⋃ i ∈ F y, U i)
  have hV (y : L) : IsOpen (V y) := upper_open q hc _
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i)
  have hcover : L ⊆ ⋃ y : L, V y :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hF ⟨y,hy⟩⟩
  obtain ⟨G,hG⟩ := hL.elim_finite_subcover V hV hcover
  refine ⟨G.biUnion F,?_⟩
  intro x hx
  obtain ⟨y,hyG,hy⟩ := mem_iUnion₂.mp (hG hx)
  have hxU : x ∈ ⋃ i ∈ F y, U i := hy (mem_singleton (q x))
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxU
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_biUnion.mpr ⟨y,hyG,hi⟩,hxi⟩

/-- A compact family in a regular space has a member whose closure
lies in the originally observed open. -/
theorem shrink_family [RegularSpace X] (H : Set (Set X))
    (hH : CompactFamily H) (U : Set X) (hU : U ∈ H) :
    ∃ V ∈ H, closure V ⊆ U := by
  classical
  let C : Set (Set X) := {V | IsOpen V ∧ closure V ⊆ U}
  have he : ⋃₀ C = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
      exact hV.2 (subset_closure hxV)
    · intro hx
      obtain ⟨V,hV,hsub⟩ := (hasBasis_opens_closure x).mem_iff.mp
        ((hH.1 U hU).mem_nhds hx)
      exact mem_sUnion.mpr ⟨V,⟨hV.2,hsub⟩,hV.1⟩
  obtain ⟨F,hF,hFH⟩ := hH.2.2 C (fun V hV => hV.1) (he.symm ▸ hU)
  have hfin (G : Finset (Set X)) (hG : ∀ V ∈ G, closure V ⊆ U) :
      closure (⋃₀ (↑G : Set (Set X))) ⊆ U := by
    induction G using Finset.induction_on with
    | empty => simp
    | @insert V G hVG ih =>
      rw [Finset.coe_insert,sUnion_insert,closure_union]
      exact union_subset (hG V (Finset.mem_insert_self _ _))
        (ih (fun W hW => hG W (Finset.mem_insert_of_mem hW)))
  exact ⟨_,hFH,hfin F (fun V hV => (hF V hV).2)⟩

theorem consonant_perfect_preimage [RegularSpace X] (q : X → Y)
    (hq : Continuous q) (hc : IsClosedMap q)
    (hf : ∀ y : Y, IsCompact (q ⁻¹' ({y} : Set Y)))
    (hY : Consonant Y) : Consonant X := by
  classical
  intro H hH U hU
  obtain ⟨V,hVH,hcl⟩ := shrink_family H hH U hU
  have hVo := hH.1 V hVH
  let T : Set Y → Set X := fun O => V ∩ q ⁻¹' O
  have hT : ∀ C : Set (Set Y), T (⋃₀ C) = ⋃₀ (T '' C) := by
    intro C
    ext x
    constructor
    · intro hx
      obtain ⟨O,hO,hxO⟩ := mem_sUnion.mp hx.2
      exact mem_sUnion.mpr ⟨T O,⟨O,hO,rfl⟩,hx.1,hxO⟩
    · rintro ⟨O,⟨P,hP,rfl⟩,hx⟩
      exact ⟨hx.1,mem_sUnion.mpr ⟨P,hP,hx.2⟩⟩
  let M := transport T H
  have hM : CompactFamily M := transport_compact T
    (fun O hO => hVo.inter (hO.preimage hq))
    (fun _ _ h x hx => ⟨hx.1,h hx.2⟩) hT H hH
  have htop : (univ : Set Y) ∈ M := by
    refine ⟨isOpen_univ,?_⟩
    simpa [T] using hVH
  obtain ⟨L,hL,_,hgen⟩ := hY M hM univ htop
  let K : Set X := q ⁻¹' L ∩ closure V
  have hK : IsCompact K := (compact_preimage q hc hf L hL).inter_right isClosed_closure
  refine ⟨K,hK,fun x hx => hcl hx.2,?_⟩
  intro O hO hKO
  let R : Set Y := (q '' (closure V \ O))ᶜ
  have hR : IsOpen R := (hc _ (isClosed_closure.inter hO.isClosed_compl)).isOpen_compl
  have hLR : L ⊆ R := by
    intro y hy hbad
    obtain ⟨x,hx,rfl⟩ := hbad
    exact hx.2 (hKO ⟨hy,hx.1⟩)
  have hm := (hgen R hR hLR).2
  apply hH.2.1 _ hm O hO
  intro x hx
  by_contra hn
  exact hx.2 ⟨x,⟨subset_closure hx.1,hn⟩,rfl⟩

/-- A fixed nonindiscrete target detects consonance of every regular
domain with a perfect clopen-base image. No path hypothesis on Z. -/
theorem perfect_clopen_detector [RegularSpace X] (q : X → Y)
    (hq : Continuous q) (hc : IsClosedMap q) (hs : Function.Surjective q)
    (hf : ∀ y : Y, IsCompact (q ⁻¹' ({y} : Set Y)))
    (hb : ClopenBasis Y) (p r : Z) (W : Set Z)
    (hW : IsOpen W) (hp : p ∈ W) (hr : r ∉ W) :
    coTopology X Z = isTopology X Z ↔ Consonant X := by
  constructor
  · intro h
    exact consonant_perfect_preimage q hq hc hf
      (consonant_clopen_range q hq hc hs hf hb p r W hW hp hr h)
  · exact consonance_all_targets

#print axioms compact_preimage
#print axioms shrink_family
#print axioms consonant_perfect_preimage
#print axioms perfect_clopen_detector

end P76PerfectRecovery
