import Mathlib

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


namespace CompactApprox
open Set Topology
universe v
section MapTransfer
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem image_pre_sub (p : X → Y) (B : Set Y) : p '' (p ⁻¹' B) ⊆ B := by
  rintro _ ⟨x,hx,rfl⟩
  exact hx

/-- A continuous map transports every compact approximation witness. -/
theorem step_image_subset [T2Space Y] (p : X → Y) (hp : Continuous p)
    (A : Set X) : p '' Step A ⊆ Step (p '' A) := by
  rintro _ ⟨x,⟨B,hBA,hB,hx⟩,rfl⟩
  refine ⟨p '' B,image_mono hBA,?_,image_closure_subset_closure_image hp ⟨x,hx,rfl⟩⟩
  exact (hB.image hp).of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) (hB.image hp).isClosed)

/-- A surjective closed map sends the closure of a full inverse image
onto the closure of the original set. -/
theorem image_closure_preimage (p : X → Y) (hp : Continuous p)
    (hc : IsClosedMap p) (hs : Function.Surjective p) (B : Set Y) :
    p '' closure (p ⁻¹' B) = closure B := by
  apply Subset.antisymm
  · exact (image_closure_subset_closure_image hp).trans
      (closure_mono (image_pre_sub p B))
  · apply closure_minimal _ (hc _ isClosed_closure)
    intro y hy
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨x,subset_closure hy,rfl⟩

/-- Exact transport of the one-step compact approximation of saturated
sets along a perfect surjection. Compact preimages are explicit. -/
theorem step_perfect_exact [T2Space X] [T2Space Y] (p : X → Y)
    (hp : Continuous p) (hc : IsClosedMap p) (hs : Function.Surjective p)
    (hk : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (B : Set Y) : p '' Step (p ⁻¹' B) = Step B := by
  apply Subset.antisymm
  · exact (step_image_subset p hp _).trans
      (step_mono (image_pre_sub p B))
  · intro y hy
    obtain ⟨K,hK,hyK⟩ := (step_compact_tests B y).mp hy
    rw [← image_closure_preimage p hp hc hs (B∩K)] at hyK
    obtain ⟨x,hx,rfl⟩ := hyK
    refine ⟨x,(step_compact_tests (p ⁻¹' B) x).mpr ⟨p ⁻¹' K,hk K hK,?_⟩,rfl⟩
    exact hx

theorem weakAC_closed_image [T2Space Y] (p : X → Y) (hp : Continuous p)
    (hc : IsClosedMap p) (hs : Function.Surjective p) (hX : WeakAC X) :
    WeakAC Y := by
  intro B hB
  by_contra hn
  have ht : Step B ⊆ B := by
    intro y hy
    by_contra hnot
    exact hn ⟨y,hy,hnot⟩
  have hpre : Step (p ⁻¹' B) ⊆ p ⁻¹' B := by
    intro x hx
    exact ht (step_mono (image_pre_sub p B)
      (step_image_subset p hp _ ⟨x,hx,rfl⟩))
  have hcl := hc _ (closed_of_step_subset hX _ hpre)
  have he : p '' (p ⁻¹' B) = B := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hy
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨x,hy,rfl⟩
  rw [he] at hcl
  exact hB hcl

theorem ac_closed_image [T2Space Y] (p : X → Y) (hp : Continuous p)
    (hc : IsClosedMap p) (hs : Function.Surjective p) (hX : AC X) :
    AC Y := by
  intro B y hy
  rw [← image_closure_preimage p hp hc hs B] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact step_mono (image_pre_sub p B)
    (step_image_subset p hp _ ⟨x,hX _ hx,rfl⟩)

end MapTransfer
#print axioms step_image_subset
#print axioms image_closure_preimage
#print axioms step_perfect_exact
#print axioms weakAC_closed_image
#print axioms ac_closed_image
end CompactApprox


namespace CompactApprox
open Set Topology
section PerfectLift
universe w
variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
variable [T2Space X] [T2Space Y]

/-- A compact-closed-test space lifts under a continuous closed map with
compact preimages of compact sets, provided the domain has the indicated
regular neighborhood shrinking property. -/
theorem weakAC_perfect_preimage (p : X → Y) (hp : Continuous p)
    (hc : IsClosedMap p)
    (hk : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (hreg : ∀ x : X, ∀ F : Set X, IsClosed F → x∉F →
      ∃ U : Set X, IsOpen U ∧ x∈U ∧ Disjoint (closure U) F)
    (hY : WeakAC Y) : WeakAC X := by
  apply (weakAC_iff_compact_closed_tests (X:=X)).mpr
  intro A hA
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let K : Set X := p ⁻¹' {p x}
  have hK : IsCompact K := hk _ isCompact_singleton
  let F : Set X := closure (A∩K)
  have hxF : x∉F := fun h => hx (hA K hK h)
  obtain ⟨U,hU,hxU,hdis⟩ := hreg x F isClosed_closure hxF
  let C : Set X := closure U
  let B : Set Y := p '' (A∩C)
  have hB : IsClosed B := by
    apply (weakAC_iff_compact_closed_tests (X:=Y)).mp hY
    intro L hL y hy
    let D : Set X := (A∩C) ∩ p ⁻¹' L
    have hEq : p '' D = B ∩ L := by
      ext z
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨⟨a,ha.1,rfl⟩,ha.2⟩
      · rintro ⟨⟨a,ha,rfl⟩,hz⟩
        exact ⟨a,⟨ha,hz⟩,rfl⟩
    have hsub : closure (B∩L) ⊆ p '' closure D := by
      apply closure_minimal _ (hc _ isClosed_closure)
      rw [← hEq]
      exact image_mono subset_closure
    obtain ⟨z,hz,rfl⟩ := hsub hy
    have hzA : z∈A := hA _ (hk L hL)
      (closure_mono (show D ⊆ A ∩ p ⁻¹' L from fun _ h => ⟨h.1.1,h.2⟩) hz)
    have hzC : z∈C :=
      closure_minimal (show D ⊆ C from fun _ h => h.1.2) isClosed_closure hz
    exact ⟨z,⟨hzA,hzC⟩,rfl⟩
  have hxB : p x ∉ B := by
    rintro ⟨z,hz,hzx⟩
    have hzK : z∈K := hzx
    exact Set.disjoint_left.mp hdis hz.2 (subset_closure ⟨hz.1,hzK⟩)
  have ho : IsOpen (U ∩ p ⁻¹' Bᶜ) :=
    hU.inter (hB.isOpen_compl.preimage hp)
  apply Filter.mem_of_superset (ho.mem_nhds ⟨hxU,hxB⟩)
  intro z hz hzA
  exact hz.2 ⟨z,⟨hzA,subset_closure hz.1⟩,rfl⟩

end PerfectLift
#print axioms weakAC_perfect_preimage
end CompactApprox


namespace CompactApprox
open Set Topology
section RefinedTransfer
universe w
variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The weak property descends even without closedness of the map:
the exact needed condition here is reflection of closed preimages. -/
theorem weakAC_quotient_image [T2Space Y] (p : X → Y) (hp : Continuous p)
    (hq : ∀ B : Set Y, IsClosed (p ⁻¹' B) → IsClosed B)
    (hX : WeakAC X) : WeakAC Y := by
  intro B hB
  by_contra hn
  have hfix : Step B ⊆ B := by
    intro y hy
    by_contra hnot
    exact hn ⟨y,hy,hnot⟩
  apply hB
  apply hq
  apply closed_of_step_subset hX
  intro x hx
  exact hfix (step_mono (image_pre_sub p B)
    (step_image_subset p hp _ ⟨x,hx,rfl⟩))

/-- Openness and continuity are equivalent to the exact lifting law
for closures of saturated sets (the forward direction used below). -/
theorem closure_preimage_open (p : X → Y) (hp : Continuous p)
    (ho : IsOpenMap p) (B : Set Y) :
    closure (p ⁻¹' B) = p ⁻¹' closure B := by
  apply Subset.antisymm
  · exact closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage hp)
  · intro x hx
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨y,hy,hyB⟩ := mem_closure_iff.mp hx (p '' U) (ho U hU) ⟨x,hxU,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨z,hz,hyB⟩

/-- The closure identity itself forces openness, without continuity. -/
theorem open_of_closure_preimage (p : X → Y)
    (h : ∀ B : Set Y, p ⁻¹' closure B ⊆ closure (p ⁻¹' B)) :
    IsOpenMap p := by
  intro U hU
  apply isClosed_compl_iff.mp
  apply isClosed_of_closure_subset
  intro y hy
  by_contra hn
  have hyU : y ∈ p '' U := by
    by_contra hnot
    exact hn hnot
  obtain ⟨x,hx,rfl⟩ := hyU
  have hcl : x ∈ closure (p ⁻¹' (p '' U)ᶜ) := h _ hy
  obtain ⟨z,hz,hnz⟩ := mem_closure_iff.mp hcl U hU hx
  exact hnz ⟨z,hz,rfl⟩

/-- For open maps with compact inverse images of compact sets,
the one-step operator commutes with inverse image, pointwise. -/
theorem step_open_perfect_preimage [T2Space X] [T2Space Y] (p : X → Y)
    (hp : Continuous p) (ho : IsOpenMap p)
    (hk : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (B : Set Y) : Step (p ⁻¹' B) = p ⁻¹' Step B := by
  apply Subset.antisymm
  · intro x hx
    exact step_mono (image_pre_sub p B)
      (step_image_subset p hp _ ⟨x,hx,rfl⟩)
  · intro x hx
    obtain ⟨K,hK,hxK⟩ := (step_compact_tests B (p x)).mp hx
    apply (step_compact_tests (p ⁻¹' B) x).mpr
    refine ⟨p ⁻¹' K,hk K hK,?_⟩
    have he := closure_preimage_open p hp ho (B∩K)
    change x ∈ closure (p ⁻¹' (B∩K))
    rw [he]
    exact hxK

/-- Strong AC lifts whenever points have closed neighborhoods
meeting their own fiber only at that point. In regular spaces this
holds for discrete fibers, in particular finite fibers. -/
theorem ac_perfect_discrete_fiber [T2Space X] [T2Space Y]
    (p : X → Y) (hp : Continuous p) (hc : IsClosedMap p)
    (hk : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (hiso : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x∈U ∧
      ∀ z ∈ closure U, p z = p x → z = x)
    (hY : AC Y) : AC X := by
  intro A x hx
  obtain ⟨U,hU,hxU,hisoU⟩ := hiso x
  let B : Set Y := p '' (A ∩ closure U)
  have hxA : x ∈ closure (A ∩ closure U) := by
    apply mem_closure_iff.mpr
    intro V hV hxV
    obtain ⟨z,hz,hzA⟩ := mem_closure_iff.mp hx (V∩U) (hV.inter hU) ⟨hxV,hxU⟩
    exact ⟨z,hz.1,hzA,subset_closure hz.2⟩
  have hxB : p x ∈ closure B :=
    image_closure_subset_closure_image hp ⟨x,hxA,rfl⟩
  obtain ⟨K,hK,hcl⟩ := (step_compact_tests B (p x)).mp (hY B hxB)
  let D : Set X := (A ∩ closure U) ∩ p ⁻¹' K
  have hEq : p '' D = B ∩ K := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz.1,rfl⟩,hz.2⟩
    · rintro ⟨⟨z,hz,rfl⟩,hzK⟩
      exact ⟨z,⟨hz,hzK⟩,rfl⟩
  have hs : closure (B∩K) ⊆ p '' closure D := by
    apply closure_minimal _ (hc _ isClosed_closure)
    rw [← hEq]
    exact image_mono subset_closure
  obtain ⟨z,hz,hzx⟩ := hs hcl
  have hzU : z∈closure U :=
    closure_minimal (show D ⊆ closure U from fun _ h => h.1.2) isClosed_closure hz
  have he : z=x := hisoU z hzU hzx
  subst z
  apply (step_compact_tests A x).mpr
  exact ⟨p ⁻¹' K,hk K hK,closure_mono (show D ⊆ A ∩ p ⁻¹' K from fun _ h => ⟨h.1.1,h.2⟩) hz⟩

end RefinedTransfer
#print axioms weakAC_quotient_image
#print axioms closure_preimage_open
#print axioms open_of_closure_preimage
#print axioms step_open_perfect_preimage
#print axioms ac_perfect_discrete_fiber
end CompactApprox


namespace CompactApprox
open Set Topology
section FiberBridge
universe w
variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite cover of each compact fiber induces an open observation
of the base. Compactness of the base then gives a finite total cover. -/
theorem compact_preimage_of_closed_fibers (p : X → Y) (hc : IsClosedMap p)
    (hf : ∀ y : Y, IsCompact (p ⁻¹' {y}))
    (K : Set Y) (hK : IsCompact K) : IsCompact (p ⁻¹' K) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro I U hU hcover
  have hw (y : K) : ∃ t : Finset I, p ⁻¹' {y.val} ⊆ ⋃ i∈t, U i := by
    apply (hf y.val).elim_finite_subcover U hU
    intro x hx
    have he : p x = y.val := hx
    exact hcover (show p x ∈ K from he ▸ y.property)
  choose t ht using hw
  let V : K → Set Y := fun y => (p '' (⋃ i∈t y, U i)ᶜ)ᶜ
  have hV : ∀ y, IsOpen (V y) := by
    intro y
    exact (hc _ (isOpen_iUnion (fun i => isOpen_iUnion (fun _ => hU i))).isClosed_compl).isOpen_compl
  have hyV : ∀ y : K, y.val∈V y := by
    intro y
    rintro ⟨x,hx,hxy⟩
    exact hx (ht y (show x∈p ⁻¹' {y.val} from hxy))
  have hcov : K ⊆ ⋃ y : K, V y := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hyV ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hV hcov
  refine ⟨s.biUnion t,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hys,hxV⟩ := mem_iUnion.mp hy
  have hxu : x∈⋃ i∈t y, U i := by
    by_contra hn
    exact hxV ⟨x,hn,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxu
  obtain ⟨hit,hxi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨y,hys,hit⟩,hxi⟩⟩

/-- Standard regularity discharges the explicit local separation premise. -/
theorem regular_shrink [RegularSpace X] (x : X) (F : Set X)
    (hF : IsClosed F) (hx : x∉F) :
    ∃ U : Set X, IsOpen U ∧ x∈U ∧ Disjoint (closure U) F := by
  obtain ⟨U,hU,hsub⟩ := (hasBasis_opens_closure x).mem_iff.mp
    (hF.isOpen_compl.mem_nhds hx)
  exact ⟨U,hU.2,hU.1,Set.disjoint_left.mpr (fun _ ha hb => hsub ha hb)⟩

/-- For regular Hausdorff spaces, WAC is invariant under perfect
surjections. No compact-preimage or local shrinking assumptions remain. -/
theorem weakAC_perfect_iff [T2Space X] [RegularSpace X] [T2Space Y]
    (p : X → Y) (hp : Continuous p) (hc : IsClosedMap p)
    (hs : Function.Surjective p) (hf : ∀ y : Y, IsCompact (p ⁻¹' {y})) :
    WeakAC X ↔ WeakAC Y := by
  constructor
  · exact weakAC_closed_image p hp hc hs
  · exact weakAC_perfect_preimage p hp hc (compact_preimage_of_closed_fibers p hc hf)
      regular_shrink

end FiberBridge
#print axioms compact_preimage_of_closed_fibers
#print axioms regular_shrink
#print axioms weakAC_perfect_iff
end CompactApprox


namespace CompactApprox
open Set Topology
section FiniteFiber
universe w
variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Finite fibers are compact and their punctured traces are closed
in T1 spaces, so regular shrinking isolates each point in its fiber. -/
theorem ac_finite_perfect_iff [T2Space X] [RegularSpace X] [T2Space Y]
    (p : X → Y) (hp : Continuous p) (hc : IsClosedMap p)
    (hs : Function.Surjective p)
    (hf : ∀ y : Y, (p ⁻¹' {y}).Finite) :
    AC X ↔ AC Y := by
  constructor
  · exact ac_closed_image p hp hc hs
  · apply ac_perfect_discrete_fiber p hp hc
      (compact_preimage_of_closed_fibers p hc (fun y => (hf y).isCompact))
    intro x
    let F : Set X := (p ⁻¹' {p x}) \ {x}
    have hF : IsClosed F := ((hf (p x)).subset Set.diff_subset).isClosed
    have hxF : x∉F := fun h => h.2 rfl
    obtain ⟨U,hU,hxU,hdis⟩ := regular_shrink x F hF hxF
    refine ⟨U,hU,hxU,?_⟩
    intro z hz he
    by_contra hne
    exact Set.disjoint_left.mp hdis hz ⟨he,hne⟩

/-- The exact pointwise law for saturated sets needs only compact
fibers, not an independently assumed compact-preimage condition. -/
theorem step_open_closed_fibers [T2Space X] [T2Space Y]
    (p : X → Y) (hp : Continuous p) (ho : IsOpenMap p)
    (hc : IsClosedMap p) (hf : ∀ y : Y, IsCompact (p ⁻¹' {y}))
    (B : Set Y) : Step (p ⁻¹' B) = p ⁻¹' Step B :=
  step_open_perfect_preimage p hp ho (compact_preimage_of_closed_fibers p hc hf) B

end FiniteFiber
#print axioms ac_finite_perfect_iff
#print axioms step_open_closed_fibers
end CompactApprox


/-! A test of the sharpness of AC versus WAC transport:
the sequential fan times a convergent sequence. -/
namespace FanObstruction
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
universe u

inductive Cone (I : Type u) where
  | tip : Cone I
  | pt (i : I) (n : ℕ) : Cone I

instance (I : Type u) : TopologicalSpace (Cone I) where
  IsOpen U := Cone.tip ∈ U → ∀ i : I, ∃ N : ℕ, ∀ n ≥ N, Cone.pt i n ∈ U
  isOpen_univ := by
    intro _ i
    exact ⟨0,fun _ _ => mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV htip i
    obtain ⟨a,ha⟩ := hU htip.1 i
    obtain ⟨b,hb⟩ := hV htip.2 i
    exact ⟨max a b,fun n hn => ⟨ha n (le_max_left _ _ |>.trans hn),
      hb n (le_max_right _ _ |>.trans hn)⟩⟩
  isOpen_sUnion := by
    intro S hS htip i
    obtain ⟨U,hUS,hU⟩ := mem_sUnion.mp htip
    obtain ⟨N,hN⟩ := hS U hUS hU i
    exact ⟨N,fun n hn => mem_sUnion.mpr ⟨U,hUS,hN n hn⟩⟩

variable {I : Type u}

theorem open_no_tip (U : Set (Cone I)) (h : Cone.tip ∉ U) : IsOpen U := by
  intro ht
  exact False.elim (h ht)

theorem point_open (i : I) (n : ℕ) : IsOpen ({Cone.pt i n} : Set (Cone I)) :=
  open_no_tip _ (by simp)

def tail (f : I → ℕ) : Set (Cone I) :=
  {x | match x with
    | Cone.tip => True
    | Cone.pt i n => f i ≤ n}

theorem tail_open (f : I → ℕ) : IsOpen (tail f) := by
  intro _ i
  exact ⟨f i,fun _ hn => hn⟩

theorem tail_closed (f : I → ℕ) : IsClosed (tail f) :=
  isOpen_compl_iff.mp (open_no_tip (tail f)ᶜ (by simp [tail]))

theorem point_closed (i : I) (n : ℕ) : IsClosed ({Cone.pt i n} : Set (Cone I)) := by
  apply isOpen_compl_iff.mp
  intro _ j
  refine ⟨n+1,?_⟩
  intro k hk he
  change Cone.pt j k = Cone.pt i n at he
  have hn : k=n := congrArg (fun x : Cone I => match x with
    | Cone.tip => 0
    | Cone.pt _ m => m) he
  omega

instance (I : Type u) : T2Space (Cone I) where
  t2 x y hne := by
    cases x with
    | tip =>
      cases y with
      | tip => exact False.elim (hne rfl)
      | pt i n =>
        refine ⟨{Cone.pt i n}ᶜ,{Cone.pt i n},(point_closed i n).isOpen_compl,
          point_open i n,by simp,by simp,?_⟩
        exact Set.disjoint_left.mpr (fun _ h1 h2 => h1 h2)
    | pt i n =>
      refine ⟨{Cone.pt i n},{Cone.pt i n}ᶜ,point_open i n,
        (point_closed i n).isOpen_compl,by simp,?_,?_⟩
      · simpa using Ne.symm hne
      · exact Set.disjoint_left.mpr (fun _ h1 h2 => h2 h1)

instance (I : Type u) : RegularSpace (Cone I) := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x U hU
  obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.mp hU
  cases x with
  | tip =>
    classical
    have htail : ∀ i : I, ∃ N : ℕ, ∀ n ≥ N, Cone.pt i n ∈ V := hV hxV
    choose f hf using htail
    refine ⟨tail f,(tail_open f).mem_nhds (by simp [tail]),tail_closed f,?_⟩
    intro z hz
    apply hVU
    cases z with
    | tip => exact hxV
    | pt i n => exact hf i n hz
  | pt i n =>
    exact ⟨{Cone.pt i n},(point_open i n).mem_nhds (by simp),
      point_closed i n,singleton_subset_iff.mpr (hVU hxV)⟩

def spoke (i : I) : Set (Cone I) := insert Cone.tip (range (Cone.pt i))

theorem spoke_compact (i : I) : IsCompact (spoke i) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro J U hU hcov
  have htip : Cone.tip ∈ spoke i := by simp [spoke]
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov htip)
  obtain ⟨N,hN⟩ := hU j hj i
  have hw (n : ℕ) : ∃ k : J, Cone.pt i n ∈ U k :=
    mem_iUnion.mp (hcov (by simp [spoke] : Cone.pt i n ∈ spoke i))
  choose k hk using hw
  refine ⟨insert j ((Finset.range N).image k),?_⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with he | hx
  · subst x
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_insert_self _ _,hj⟩⟩
  · obtain ⟨n,rfl⟩ := hx
    by_cases hn : N≤n
    · exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_insert_self _ _,hN n hn⟩⟩
    · exact mem_iUnion.mpr ⟨k n,mem_iUnion.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨n,Finset.mem_range.mpr (by omega),rfl⟩),hk n⟩⟩

/-- The fan is a strong compact-approximation space, even with
arbitrarily many branches. -/
theorem cone_AC : CompactApprox.AC (Cone I) := by
  classical
  intro A x hx
  cases x with
  | pt i n =>
    have ha : Cone.pt i n ∈ A := by
      obtain ⟨z,hz,hzA⟩ := mem_closure_iff.mp hx _ (point_open i n) (by simp)
      have he : z=Cone.pt i n := hz
      simpa [he] using hzA
    exact (CompactApprox.subset_step A) ha
  | tip =>
    by_cases ht : Cone.tip ∈ A
    · exact (CompactApprox.subset_step A) ht
    · have hbranch : ∃ i : I, ∀ N : ℕ, ∃ n ≥ N, Cone.pt i n ∈ A := by
        by_contra hn
        have hw : ∀ i : I, ∃ N : ℕ, ∀ n ≥ N, Cone.pt i n ∉ A := by
          intro i
          by_contra hi
          apply hn
          refine ⟨i,?_⟩
          intro N
          by_contra hN
          exact hi ⟨N,fun n hn' ha => hN ⟨n,hn',ha⟩⟩
        choose f hf using hw
        obtain ⟨z,hz,hzA⟩ := mem_closure_iff.mp hx (tail f) (tail_open f) (by simp [tail])
        cases z with
        | tip => exact ht hzA
        | pt i n => exact hf i n hz hzA
      obtain ⟨i,hi⟩ := hbranch
      apply (CompactApprox.step_compact_tests A Cone.tip).mpr
      refine ⟨spoke i,spoke_compact i,?_⟩
      apply mem_closure_iff.mpr
      intro U hU htU
      obtain ⟨N,hN⟩ := hU htU i
      obtain ⟨n,hn,ha⟩ := hi N
      exact ⟨Cone.pt i n,hN n hn,ha,by simp [spoke]⟩

/-- Compact subsets of the countable fan meet only finitely many
spokes away from the tip. -/
theorem compact_finitely_many_spokes (K : Set (Cone ℕ)) (hK : IsCompact K) :
    ∃ J : Finset ℕ, ∀ n m, Cone.pt n m ∈ K → n∈J := by
  classical
  have hw (n : ℕ) : ∃ m : ℕ, (∃ j, Cone.pt n j ∈ K) → Cone.pt n m ∈ K := by
    by_cases h : ∃ j, Cone.pt n j ∈ K
    · obtain ⟨m,hm⟩ := h
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun hn => False.elim (h hn)⟩
  choose m hm using hw
  let U : Option ℕ → Set (Cone ℕ) := fun n =>
    match n with
    | none => tail (fun i => m i+1)
    | some i => range (Cone.pt i)
  have hU (n : Option ℕ) : IsOpen (U n) := by
    cases n with
    | none => exact tail_open _
    | some i => exact open_no_tip _ (by rintro ⟨k,hk⟩; cases hk)
  have hcov : K ⊆ ⋃ n, U n := by
    intro x _
    cases x with
    | tip => exact mem_iUnion.mpr ⟨none,by simp [U,tail]⟩
    | pt n k => exact mem_iUnion.mpr ⟨some n,⟨k,rfl⟩⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U hU hcov
  refine ⟨t.image (fun o => o.getD 0),?_⟩
  intro n k hk
  obtain ⟨a,ha⟩ := mem_iUnion.mp (ht (hm n ⟨k,hk⟩))
  obtain ⟨hat,hau⟩ := mem_iUnion.mp ha
  cases a with
  | none =>
    change m n+1 ≤ m n at hau
    omega
  | some i =>
    obtain ⟨j,hj⟩ := hau
    have he : i=n := congrArg (fun x : Cone ℕ => match x with
      | Cone.tip => 0
      | Cone.pt a _ => a) hj
    subst i
    exact Finset.mem_image.mpr ⟨some n,hat,rfl⟩

abbrev Fan := Cone ℕ
abbrev Seq := Cone Unit

instance : CompactSpace Seq where
  isCompact_univ := by
    have he : spoke () = (univ : Set Seq) := by
      ext x
      cases x with
      | tip => simp [spoke]
      | pt i n =>
        cases i
        simp [spoke]
    rw [← he]
    exact spoke_compact ()

def Bad : Set (Fan × Seq) := {z | ∃ n m : ℕ, z=(Cone.pt n m,Cone.pt () n)}
def limitPoint : Fan × Seq := (Cone.tip,Cone.tip)

theorem limit_closure : limitPoint ∈ closure Bad := by
  apply mem_closure_iff.mpr
  intro W hW hw
  obtain ⟨U,V,hU,hV,hu,hv,hsub⟩ := isOpen_prod_iff.mp hW Cone.tip Cone.tip hw
  obtain ⟨n,hn⟩ := hV hv ()
  obtain ⟨m,hm⟩ := hU hu n
  exact ⟨(Cone.pt n m,Cone.pt () n),hsub ⟨hm m le_rfl,hn n le_rfl⟩,n,m,rfl⟩

theorem limit_not_step : limitPoint ∉ CompactApprox.Step Bad := by
  intro h
  obtain ⟨K,hK,hcl⟩ := (CompactApprox.step_compact_tests Bad limitPoint).mp h
  obtain ⟨J,hJ⟩ := compact_finitely_many_spokes (Prod.fst '' K) (hK.image continuous_fst)
  let F : Set Seq := (fun n : ℕ => Cone.pt () n) '' (J : Set ℕ)
  have hF : IsClosed F := (J.finite_toSet.image _).isClosed
  have ht : (Cone.tip : Seq) ∉ F := by
    rintro ⟨n,_,he⟩
    cases he
  let W : Set (Fan × Seq) := Prod.snd ⁻¹' Fᶜ
  have hW : IsOpen W := hF.isOpen_compl.preimage continuous_snd
  obtain ⟨z,hz,hzB,hzK⟩ := mem_closure_iff.mp hcl W hW ht
  obtain ⟨n,m,rfl⟩ := hzB
  exact hz ⟨n,hJ n m ⟨(Cone.pt n m,Cone.pt () n),hzK,rfl⟩,rfl⟩

theorem product_not_AC : ¬ CompactApprox.AC (Fan × Seq) :=
  fun h => limit_not_step (h Bad limit_closure)

#print axioms spoke_compact
#print axioms cone_AC
#print axioms compact_finitely_many_spokes
#print axioms limit_closure
#print axioms limit_not_step
#print axioms product_not_AC
end FanObstruction


namespace FanObstruction
open Set Topology
set_option autoImplicit false
set_option warningAsError true

theorem fan_weakAC : CompactApprox.WeakAC Fan := by
  intro A hA
  by_contra hn
  apply hA
  apply isClosed_of_closure_subset
  intro x hx
  by_contra hnot
  exact hn ⟨x,cone_AC A hx,hnot⟩

theorem projection_compact_fibers (y : Fan) :
    IsCompact ((Prod.fst : Fan × Seq → Fan) ⁻¹' {y}) := by
  have he : (Prod.fst : Fan × Seq → Fan) ⁻¹' {y} =
      (fun z : Seq => (y,z)) '' (univ : Set Seq) := by
    ext x
    constructor
    · intro hx
      have hx' : x.1=y := hx
      exact ⟨x.2,mem_univ _,Prod.ext hx'.symm rfl⟩
    · rintro ⟨z,_,rfl⟩
      rfl
  rw [he]
  exact isCompact_univ.image (continuous_const.prodMk continuous_id)

theorem product_weakAC : CompactApprox.WeakAC (Fan × Seq) :=
  (CompactApprox.weakAC_perfect_iff (Prod.fst : Fan × Seq → Fan)
    continuous_fst isClosedMap_fst_of_compactSpace
    (fun y => ⟨(y,Cone.tip),rfl⟩) projection_compact_fibers).mpr fan_weakAC

/-- An open perfect surjection can fail to lift AC. All spaces,
topologies, compactness, and the obstruction are explicit. -/
theorem open_perfect_AC_counterexample :
    Continuous (Prod.fst : Fan × Seq → Fan) ∧
    IsOpenMap (Prod.fst : Fan × Seq → Fan) ∧
    IsClosedMap (Prod.fst : Fan × Seq → Fan) ∧
    Function.Surjective (Prod.fst : Fan × Seq → Fan) ∧
    (∀ y : Fan, IsCompact ((Prod.fst : Fan × Seq → Fan) ⁻¹' {y})) ∧
    CompactApprox.AC Fan ∧ CompactApprox.WeakAC (Fan × Seq) ∧
    ¬ CompactApprox.AC (Fan × Seq) :=
  ⟨continuous_fst,isOpenMap_fst,isClosedMap_fst_of_compactSpace,
    (fun y => ⟨(y,Cone.tip),rfl⟩),projection_compact_fibers,
    cone_AC,product_weakAC,product_not_AC⟩

#print axioms fan_weakAC
#print axioms projection_compact_fibers
#print axioms product_weakAC
#print axioms open_perfect_AC_counterexample
end FanObstruction


namespace FanObstruction
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {I : Type u}

/-- The finite-support property of compact fan traces does not
depend on countability of the set of branches. -/
theorem compact_support (i0 : I) (K : Set (Cone I)) (hK : IsCompact K) :
    ∃ J : Finset I, ∀ i n, Cone.pt i n ∈ K → i∈J := by
  classical
  have hw (i : I) : ∃ m : ℕ, (∃ j, Cone.pt i j ∈ K) → Cone.pt i m ∈ K := by
    by_cases h : ∃ j, Cone.pt i j ∈ K
    · obtain ⟨m,hm⟩ := h
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun hn => False.elim (h hn)⟩
  choose m hm using hw
  let U : Option I → Set (Cone I) := fun o =>
    match o with
    | none => tail (fun i => m i+1)
    | some i => range (Cone.pt i)
  have hU (o : Option I) : IsOpen (U o) := by
    cases o with
    | none => exact tail_open _
    | some i => exact open_no_tip _ (by rintro ⟨k,hk⟩; cases hk)
  have hcov : K ⊆ ⋃ o, U o := by
    intro x _
    cases x with
    | tip => exact mem_iUnion.mpr ⟨none,by simp [U,tail]⟩
    | pt i k => exact mem_iUnion.mpr ⟨some i,⟨k,rfl⟩⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U hU hcov
  refine ⟨t.image (fun o => o.getD i0),?_⟩
  intro i k hk
  obtain ⟨a,ha⟩ := mem_iUnion.mp (ht (hm i ⟨k,hk⟩))
  obtain ⟨hat,hau⟩ := mem_iUnion.mp ha
  cases a with
  | none =>
    change m i+1 ≤ m i at hau
    omega
  | some j =>
    obtain ⟨n,hn⟩ := hau
    have he : j=i := congrArg (fun x : Cone I => match x with
      | Cone.tip => i0
      | Cone.pt a _ => a) hn
    subst j
    exact Finset.mem_image.mpr ⟨some i,hat,rfl⟩

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

def BadAt (y : Y) : Set (Cone Y × Y) :=
  {z | ∃ i : Y, ∃ n : ℕ, i≠y ∧ z=(Cone.pt i n,i)}

omit [T2Space Y] in
theorem badAt_closure (y : Y) (hy : y∈closure ({y}ᶜ : Set Y)) :
    (Cone.tip,y) ∈ closure (BadAt y) := by
  apply mem_closure_iff.mpr
  intro W hW hw
  obtain ⟨U,V,hU,hV,hu,hv,hsub⟩ := isOpen_prod_iff.mp hW Cone.tip y hw
  obtain ⟨i,hi,hiy⟩ := mem_closure_iff.mp hy V hV hv
  obtain ⟨n,hn⟩ := hU hu i
  exact ⟨(Cone.pt i n,i),hsub ⟨hn n le_rfl,hi⟩,i,n,hiy,rfl⟩

theorem badAt_not_step (y : Y) : (Cone.tip,y) ∉ CompactApprox.Step (BadAt y) := by
  intro h
  obtain ⟨K,hK,hcl⟩ := (CompactApprox.step_compact_tests (BadAt y) (Cone.tip,y)).mp h
  obtain ⟨J,hJ⟩ := compact_support y (Prod.fst '' K) (hK.image continuous_fst)
  let F : Set Y := (↑J : Set Y) \ {y}
  have hF : IsClosed F := (J.finite_toSet.subset (fun _ h => h.1)).isClosed
  have hyF : y∉F := fun h => h.2 rfl
  let W : Set (Cone Y × Y) := Prod.snd ⁻¹' Fᶜ
  obtain ⟨z,hz,hzB,hzK⟩ := mem_closure_iff.mp hcl W
    (hF.isOpen_compl.preimage continuous_snd) hyF
  obtain ⟨i,n,hi,rfl⟩ := hzB
  exact hz ⟨hJ i n ⟨(Cone.pt i n,i),hzK,rfl⟩,hi⟩

/-- Every non-isolated point of a Hausdorff factor obstructs strong
compact approximation in a product with a suitable AC fan. -/
theorem product_not_AC_at_nonisolated (y : Y)
    (hy : y∈closure ({y}ᶜ : Set Y)) : ¬ CompactApprox.AC (Cone Y × Y) :=
  fun h => badAt_not_step y (h (BadAt y) (badAt_closure y hy))

omit [T2Space Y] in
theorem compact_nondiscrete_point [CompactSpace Y] (hinf : ¬ Finite Y) :
    ∃ y : Y, y∈closure ({y}ᶜ : Set Y) := by
  classical
  by_contra hn
  have ho (y : Y) : IsOpen ({y} : Set Y) := by
    have hy : y∉closure ({y}ᶜ : Set Y) := fun h => hn ⟨y,h⟩
    have he : ({y} : Set Y) = (closure ({y}ᶜ : Set Y))ᶜ := by
      ext z
      constructor
      · intro hz
        have hz' : z=y := hz
        exact hz'.symm ▸ hy
      · intro hz
        by_contra hnot
        exact hz (subset_closure hnot)
    rw [he]
    exact isClosed_closure.isOpen_compl
  have hcov : (univ : Set Y) ⊆ ⋃ y : Y, ({y} : Set Y) :=
    fun y _ => mem_iUnion.mpr ⟨y,rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun y : Y => ({y} : Set Y)) ho hcov
  have he : (univ : Set Y) = ↑F := by
    ext y
    constructor
    · intro _
      obtain ⟨z,hz⟩ := mem_iUnion.mp (hF (mem_univ y))
      obtain ⟨hzF,hyz⟩ := mem_iUnion.mp hz
      have he' : y=z := hyz
      exact he'.symm ▸ hzF
    · intro _
      exact mem_univ _
  exact hinf (Set.finite_univ_iff.mp (he.symm ▸ F.finite_toSet))

theorem finite_factor_AC [Finite Y] {X : Type u} [TopologicalSpace X]
    [T2Space X] [RegularSpace X] (hX : CompactApprox.AC X) : CompactApprox.AC (X × Y) := by
  cases isEmpty_or_nonempty Y with
  | inl h =>
    letI := h
    intro A x _
    exact isEmptyElim x.2
  | inr h =>
    letI := h
    letI : CompactSpace Y := Finite.compactSpace
    apply (CompactApprox.ac_finite_perfect_iff (Prod.fst : X × Y → X)
      continuous_fst isClosedMap_fst_of_compactSpace
      (fun x => ⟨(x,Classical.choice h),rfl⟩) ?_).mpr hX
    intro x
    let g : ((Prod.fst : X × Y → X) ⁻¹' {x}) → Y := fun z => z.val.2
    letI : Finite ((Prod.fst : X × Y → X) ⁻¹' {x}) := Finite.of_injective g (by
      intro a b h
      apply Subtype.ext
      exact Prod.ext (a.property.trans b.property.symm) h)
    exact Set.toFinite _

/-- Exact classification using just one universal test fan:
a compact Hausdorff factor preserves AC on its own indexed fan
if and only if the factor is finite. -/
theorem compact_factor_finite_iff [CompactSpace Y] :
    Finite Y ↔ CompactApprox.AC (Cone Y × Y) := by
  classical
  constructor
  · intro h
    letI := h
    exact finite_factor_AC cone_AC
  · intro h
    by_contra hn
    obtain ⟨y,hy⟩ := compact_nondiscrete_point hn
    exact product_not_AC_at_nonisolated y hy h

#print axioms compact_support
#print axioms badAt_closure
#print axioms badAt_not_step
#print axioms product_not_AC_at_nonisolated
#print axioms compact_nondiscrete_point
#print axioms finite_factor_AC
#print axioms compact_factor_finite_iff
end FanObstruction


namespace FanObstruction
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X]
variable [TopologicalSpace Y] [T2Space Y]

/-- Discrete factors, even infinite, preserve strong compact
approximation. The compact witness can be kept in one open slice. -/
theorem discrete_factor_AC (hY : ∀ y : Y, IsOpen ({y} : Set Y))
    (hX : CompactApprox.AC X) : CompactApprox.AC (X × Y) := by
  intro A z hz
  let f : X → X × Y := fun x => (x,z.2)
  let B : Set X := f ⁻¹' A
  have hx : z.1∈closure B := by
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨w,hw,hwA⟩ := mem_closure_iff.mp hz (U ×ˢ {z.2})
      (hU.prod (hY z.2)) ⟨hxU,rfl⟩
    have he : w.2=z.2 := hw.2
    refine ⟨w.1,hw.1,?_⟩
    change (w.1,z.2)∈A
    have he' : w=(w.1,z.2) := Prod.ext rfl he
    exact he' ▸ hwA
  obtain ⟨K,hK,hcl⟩ := (CompactApprox.step_compact_tests B z.1).mp (hX B hx)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  apply (CompactApprox.step_compact_tests A z).mpr
  refine ⟨f '' K,hK.image hf,?_⟩
  have hsub : f '' (B∩K) ⊆ A∩f '' K := by
    rintro w ⟨x,hx,rfl⟩
    exact ⟨hx.1,⟨x,hx.2,rfl⟩⟩
  have hmem : f z.1∈closure (f '' (B∩K)) :=
    image_closure_subset_closure_image hf ⟨z.1,hcl,rfl⟩
  exact closure_mono hsub hmem

omit [TopologicalSpace X] [T2Space X] [T2Space Y] in
theorem singleton_open_of_no_cluster (y : Y)
    (hy : y∉closure ({y}ᶜ : Set Y)) : IsOpen ({y} : Set Y) := by
  have he : ({y} : Set Y)=(closure ({y}ᶜ : Set Y))ᶜ := by
    ext z
    constructor
    · intro hz
      have hz' : z=y := hz
      exact hz'.symm ▸ hy
    · intro hz
      by_contra h
      exact hz (subset_closure h)
  rw [he]
  exact isClosed_closure.isOpen_compl

omit [TopologicalSpace X] [T2Space X] in
/-- An exact product test for discreteness: no compactness premise
on the second factor is needed. -/
theorem discrete_iff_fan_product_AC :
    (∀ y : Y, IsOpen ({y} : Set Y)) ↔ CompactApprox.AC (Cone Y × Y) := by
  constructor
  · intro h
    exact discrete_factor_AC h cone_AC
  · intro h y
    apply singleton_open_of_no_cluster
    intro hy
    exact product_not_AC_at_nonisolated y hy h

#print axioms discrete_factor_AC
#print axioms discrete_iff_fan_product_AC
end FanObstruction
