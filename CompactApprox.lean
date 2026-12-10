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
      (closure_mono (fun _ ⟨x,hx,rfl⟩ => hx))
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
      (step_mono (fun _ ⟨x,hx,rfl⟩ => hx))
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
    exact ht (step_mono (fun _ ⟨z,hz,rfl⟩ => hz)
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
  exact step_mono (fun _ ⟨z,hz,rfl⟩ => hz)
    (step_image_subset p hp _ ⟨x,hX _ hx,rfl⟩)

end MapTransfer
#print axioms step_image_subset
#print axioms image_closure_preimage
#print axioms step_perfect_exact
#print axioms weakAC_closed_image
#print axioms ac_closed_image
end CompactApprox
