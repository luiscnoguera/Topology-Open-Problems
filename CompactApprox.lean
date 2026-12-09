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
