import Mathlib

/-! Transfer experiments: D-space finite-stage certificates and Efimov
clopen trace obstructions. These lemmas do not settle the open problems. -/
set_option autoImplicit false
set_option warningAsError true
open Set
universe u

namespace TopologyTransfers

section DSpace
variable {X : Type u} [TopologicalSpace X] [T1Space X]

def stage (N : X → Set X) (A : Finset X) : Set X :=
  ⋃ i ∈ A, N i

/-- A local criterion for a closed discrete subset in a T1 space. -/
def LocalKernel (D : Set X) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ D, y ∈ U → y = x

omit [T1Space X] in
theorem localKernel_closed {D : Set X} (h : LocalKernel D) : IsClosed D := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U, hU, hxU, hu⟩ := h x
  apply Filter.mem_of_superset (hU.mem_nhds hxU)
  intro y hy hyD
  exact hx (hu y hyD hy ▸ hyD)

/-- If finite batches cover the space, and later centers avoid every
earlier batch's assigned neighborhoods, their union is a closed discrete
covering kernel. This isolates the terminal invariant of a covering game. -/
theorem finite_stage_kernel (N : X → Set X) (A : ℕ → Finset X)
    (hN : ∀ x, IsOpen (N x))
    (hcover : ∀ x, ∃ n, x ∈ stage N (A n))
    (hlate : ∀ n m, n < m → ∀ x ∈ A m, x ∉ stage N (A n)) :
    ∃ D : Set X, IsClosed D ∧ LocalKernel D ∧
      (∀ x, ∃ y ∈ D, x ∈ N y) := by
  classical
  let D : Set X := {x | ∃ n, x ∈ A n}
  have hlocal : LocalKernel D := by
    intro x
    obtain ⟨n, hn⟩ := hcover x
    let F := (Finset.range (n + 1)).biUnion A
    let U := stage N (A n)
    have hU : IsOpen U := by
      exact isOpen_iUnion fun i => isOpen_iUnion fun _ => hN i
    have hfinite : ((↑F : Set X) \ {x}).Finite :=
      F.finite_toSet.subset fun _ hy => hy.1
    refine ⟨U \ ((↑F : Set X) \ {x}), hU.sdiff hfinite.isClosed, ⟨hn, ?_⟩, ?_⟩
    · simp
    · intro y hy hyU
      obtain ⟨m, hm⟩ := hy
      have hmn : m ≤ n := by
        by_contra h
        exact hlate n m (Nat.lt_of_not_ge h) y hm hyU.1
      have hyF : y ∈ F :=
        Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), hm⟩
      by_contra hne
      exact hyU.2 ⟨hyF, by simpa only [Set.mem_singleton_iff] using hne⟩
  refine ⟨D, localKernel_closed hlocal, hlocal, ?_⟩
  intro x
  obtain ⟨n, hn⟩ := hcover x
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hn
  obtain ⟨hya, hyN⟩ := Set.mem_iUnion.mp hy
  exact ⟨y, ⟨n, hya⟩, hyN⟩

omit [T1Space X] in
/-- A finite-stage extension exists whenever the residual target is compact.
This is the local move in the usual sigma-compact D-space argument. -/
theorem compact_residual_step (N : X → Set X) (K O : Set X)
    (hN : ∀ x, IsOpen (N x)) (hself : ∀ x, x ∈ N x)
    (hK : IsCompact K) (hO : IsOpen O) :
    ∃ A : Finset X, (∀ x ∈ A, x ∉ O) ∧ K \ O ⊆ stage N A := by
  classical
  let Z := {x : X // x ∉ O}
  have hres : IsCompact (K \ O) := hK.diff hO
  have hc : K \ O ⊆ ⋃ z : Z, N z.val := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx.2⟩, hself x⟩
  obtain ⟨t, ht⟩ := hres.elim_finite_subcover (fun z : Z => N z.val)
    (fun z => hN z.val) hc
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact z.property
  · intro x hx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hzt, hxN⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨z.val, Set.mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨z, hzt, rfl⟩, hxN⟩⟩

end DSpace

section Clopen
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

/-- Explicit clopen local basis: no unmentioned separation hypothesis. -/
def ClopenBasis : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U

def EventuallyIn (s : ℕ → X) (U : Set X) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, s n ∈ U

def Splits (s : ℕ → X) (U : Set X) : Prop :=
  ¬ EventuallyIn s U ∧ ¬ EventuallyIn s Uᶜ

def Converges (s : ℕ → X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → EventuallyIn s U

/-- Every compact space contains a point in all closed tails. -/
theorem closed_tail_point (s : ℕ → X) :
    ∃ x : X, ∀ N : ℕ, x ∈ closure (s '' {n : ℕ | N ≤ n}) := by
  let T : ℕ → Set X := fun N => closure (s '' {n : ℕ | N ≤ n})
  have h : ((univ : Set X) ∩ ⋂ N, T N).Nonempty := by
    apply isCompact_univ.inter_iInter_nonempty T
    · intro i
      exact isClosed_closure
    · intro t
      let m : ℕ := t.sup id
      refine ⟨s m, mem_univ _, Set.mem_iInter.mpr ?_⟩
      intro i
      apply Set.mem_iInter.mpr
      intro hi
      apply subset_closure
      exact ⟨m, Finset.le_sup (f := id) hi, rfl⟩
  obtain ⟨x, _, hx⟩ := h
  exact ⟨x, fun N => Set.mem_iInter.mp hx N⟩

omit [CompactSpace X] in
theorem eventually_closed_contains_tail_point {s : ℕ → X} {x : X}
    (hx : ∀ N : ℕ, x ∈ closure (s '' {n : ℕ | N ≤ n}))
    {U : Set X} (hU : IsClosed U) (h : EventuallyIn s U) :
    x ∈ U := by
  obtain ⟨N, hN⟩ := h
  apply closure_minimal _ hU (hx N)
  intro y hy
  obtain ⟨n, hn, rfl⟩ := hy
  exact hN n hn

/-- Compact clopen-basis convergence iff no clopen splits the sequence.
For injective sequences this is an exact obstruction to nontrivial convergence. -/
theorem no_split_iff_converges (hb : ClopenBasis (X := X)) (s : ℕ → X) :
    (∀ U : Set X, IsClopen U → ¬ Splits s U) ↔ ∃ x, Converges s x := by
  classical
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := closed_tail_point s
    refine ⟨x, ?_⟩
    intro U hU hxU
    obtain ⟨V, hV, hxV, hVU⟩ := hb x U hU hxU
    have hev : EventuallyIn s V := by
      by_contra hn
      have hec : EventuallyIn s Vᶜ := by
        by_contra hnc
        exact hs V hV ⟨hn, hnc⟩
      exact (eventually_closed_contains_tail_point hx hV.compl.isClosed hec) hxV
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun n hn => hVU (hN n hn)⟩
  · rintro ⟨x, hx⟩ U hU hsplit
    by_cases h : x ∈ U
    · exact hsplit.1 (hx U hU.isOpen h)
    · exact hsplit.2 (hx Uᶜ hU.compl.isOpen h)

/-- Disjoint closed sets in a compact space with a clopen local basis can
be separated by a clopen, using a finite subcover. -/
theorem clopen_separator (hb : ClopenBasis (X := X)) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ U ⊆ Bᶜ := by
  classical
  let I := {V : Set X // IsClopen V ∧ V ⊆ Bᶜ}
  have hc : A ⊆ ⋃ i : I, i.val := by
    intro x hx
    obtain ⟨V, hV, hxV, hVB⟩ := hb x Bᶜ hB.isOpen_compl
      (fun hxB => Set.disjoint_left.mp hd hx hxB)
    exact Set.mem_iUnion.mpr ⟨⟨V, hV, hVB⟩, hxV⟩
  obtain ⟨t, ht⟩ := hA.isCompact.elim_finite_subcover
    (fun i : I => i.val) (fun i => i.property.1.isOpen) hc
  refine ⟨⋃ i ∈ t, i.val, isClopen_biUnion_finset (fun i _ => i.property.1), ht, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨_, hxi⟩ := Set.mem_iUnion.mp hi
  exact i.property.2 hxi

def FullTrace (s : ℕ → X) : Prop :=
  ∀ A : Set ℕ, ∃ U : Set X, IsClopen U ∧ ∀ n, s n ∈ U ↔ n ∈ A

/-- Full Boolean trace is equivalent to disjoint closures of every
complementary pair of subranges. The Stone-Cech embedding step is separate. -/
theorem full_trace_iff_disjoint_closures (hb : ClopenBasis (X := X)) (s : ℕ → X) :
    FullTrace s ↔ ∀ A : Set ℕ,
      Disjoint (closure (s '' A)) (closure (s '' Aᶜ)) := by
  classical
  constructor
  · intro ht A
    obtain ⟨U, hU, hu⟩ := ht A
    have h1 : closure (s '' A) ⊆ U := by
      apply closure_minimal _ hU.isClosed
      rintro y ⟨n, hn, rfl⟩
      exact (hu n).mpr hn
    have h2 : closure (s '' Aᶜ) ⊆ Uᶜ := by
      apply closure_minimal _ hU.compl.isClosed
      rintro y ⟨n, hn, rfl⟩
      exact fun hs => hn ((hu n).mp hs)
    exact Set.disjoint_left.mpr (fun x hx hy => h2 hy (h1 hx))
  · intro hd A
    obtain ⟨U, hU, h1, h2⟩ := clopen_separator hb isClosed_closure isClosed_closure (hd A)
    refine ⟨U, hU, fun n => ⟨?_, ?_⟩⟩
    · intro hn
      by_contra ha
      exact h2 hn (subset_closure ⟨n, ha, rfl⟩)
    · intro hn
      exact h1 (subset_closure ⟨n, hn, rfl⟩)

end Clopen

#print axioms localKernel_closed
#print axioms finite_stage_kernel
#print axioms compact_residual_step
#print axioms no_split_iff_converges
#print axioms full_trace_iff_disjoint_closures
end TopologyTransfers


namespace TopologyTransfers
section SigmaCompact
variable {X : Type u} [TopologicalSpace X] [T1Space X]

omit [TopologicalSpace X] [T1Space X] in
theorem stage_mono (N : X → Set X) {A B : Finset X} (h : A ⊆ B) :
    stage N A ⊆ stage N B := by
  intro x hx
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hya, hxy⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨h hya, hxy⟩⟩

omit [T1Space X] in
theorem stage_open (N : X → Set X) (hN : ∀ x, IsOpen (N x)) (A : Finset X) :
    IsOpen (stage N A) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => hN i

omit [TopologicalSpace X] [T1Space X] in
theorem stage_union [DecidableEq X] (N : X → Set X) (A B : Finset X) :
    stage N (A ∪ B) = stage N A ∪ stage N B := by
  classical
  ext x
  simp only [stage, Set.mem_iUnion, Finset.mem_union, Set.mem_union]
  constructor
  · rintro ⟨i, hi, hx⟩
    rcases hi with h | h
    · exact Or.inl ⟨i, h, hx⟩
    · exact Or.inr ⟨i, h, hx⟩
  · rintro (⟨i, hi, hx⟩ | ⟨i, hi, hx⟩)
    · exact ⟨i, Or.inl hi, hx⟩
    · exact ⟨i, Or.inr hi, hx⟩

/-- Full sigma-compact D-space argument: legal compact-residual steps
produce a countable closed discrete kernel, not merely a conditional schedule. -/
theorem sigma_compact_kernel (N : X → Set X)
    (hN : ∀ x, IsOpen (N x)) (hself : ∀ x, x ∈ N x)
    (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hcover : ∀ x : X, ∃ n, x ∈ K n) :
    ∃ D : Set X, IsClosed D ∧ LocalKernel D ∧
      (∀ x, ∃ y ∈ D, x ∈ N y) := by
  classical
  have hstep : ∀ (n : ℕ) (C : Finset X), ∃ A : Finset X,
      (∀ x ∈ A, x ∉ stage N C) ∧ K n \ stage N C ⊆ stage N A :=
    fun n C => compact_residual_step N (K n) (stage N C) hN hself
      (hK n) (stage_open N hN C)
  choose next hnext using hstep
  let C : ℕ → Finset X := Nat.rec ∅ (fun n prev => prev ∪ next n prev)
  let A : ℕ → Finset X := fun n => next n (C n)
  have hC0 : C 0 = ∅ := rfl
  have hCs (n : ℕ) : C (n+1) = C n ∪ A n := rfl
  have hmono : Monotone C := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hCs]
    exact Finset.subset_union_left
  have hA (n : ℕ) : A n ⊆ C (n+1) := by
    rw [hCs]
    exact Finset.subset_union_right
  have hprior : ∀ n x, x ∈ stage N (C n) → ∃ m, m < n ∧ x ∈ stage N (A m) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [hC0] at hx
      simp [stage] at hx
    | succ n ih =>
      intro x hx
      rw [hCs, stage_union] at hx
      rcases hx with hx | hx
      · obtain ⟨m, hm, hxm⟩ := ih x hx
        exact ⟨m, Nat.lt_succ_of_lt hm, hxm⟩
      · exact ⟨n, Nat.lt_succ_self n, hx⟩
  apply finite_stage_kernel N A hN
  · intro x
    obtain ⟨n, hn⟩ := hcover x
    by_cases h : x ∈ stage N (C n)
    · obtain ⟨m, _, hm⟩ := hprior n x h
      exact ⟨m, hm⟩
    · exact ⟨n, (hnext n (C n)).2 ⟨hn, h⟩⟩
  · intro n m hnm x hx hxn
    have hsub : A n ⊆ C m := (hA n).trans (hmono (Nat.succ_le_of_lt hnm))
    exact (hnext m (C m)).1 x hx (stage_mono N hsub hxn)

end SigmaCompact
#print axioms sigma_compact_kernel
end TopologyTransfers


namespace TopologyTransfers
section EfimovBridge
open Filter
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- In mathlib the compact Hausdorff space of ultrafilters on a discrete
type is a model of its Stone-Cech compactification. -/
theorem trace_ultrafilter_mem (s : ℕ → X) (U : Set X)
    (hU : IsClopen U) (b : Ultrafilter ℕ) :
    Ultrafilter.extend s b ∈ U ↔ s ⁻¹' U ∈ b := by
  have ht := (ultrafilter_extend_eq_iff (f := s) (b := b)
    (c := Ultrafilter.extend s b)).mp rfl
  constructor
  · intro hx
    exact ht (hU.isOpen.mem_nhds hx)
  · intro h
    by_contra hx
    have hcomp : s ⁻¹' Uᶜ ∈ b := ht (hU.compl.isOpen.mem_nhds hx)
    exact (Ultrafilter.compl_mem_iff_not_mem.mp hcomp) h

/-- The full trace criterion implies an injective continuous Stone-Cech
extension, using separation of distinct ultrafilters by a subset of ℕ. -/
theorem full_trace_injective_extend (s : ℕ → X) (hs : FullTrace s) :
    Function.Injective (Ultrafilter.extend s) := by
  intro a b hab
  rw [← Ultrafilter.coe_le_coe]
  intro A hA
  obtain ⟨U, hU, hu⟩ := hs A
  have he : s ⁻¹' U = A := Set.ext hu
  have hb : Ultrafilter.extend s b ∈ U :=
    (trace_ultrafilter_mem s U hU b).mpr (he.symm ▸ hA)
  have ha : s ⁻¹' U ∈ a :=
    (trace_ultrafilter_mem s U hU a).mp (hab.symm ▸ hb)
  rwa [he] at ha

/-- An injective extension separates the closures of complementary
subranges by disjoint compact images of basic clopens. -/
theorem extend_disjoint_closures (s : ℕ → X)
    (hs : Function.Injective (Ultrafilter.extend s)) (A : Set ℕ) :
    Disjoint (closure (s '' A)) (closure (s '' Aᶜ)) := by
  let E := Ultrafilter.extend s
  let U : Set (Ultrafilter ℕ) := {b | A ∈ b}
  let V : Set (Ultrafilter ℕ) := {b | Aᶜ ∈ b}
  have hU : IsClosed (E '' U) :=
    ((ultrafilter_isClosed_basic A).isCompact.image (continuous_ultrafilter_extend s)).isClosed
  have hV : IsClosed (E '' V) :=
    ((ultrafilter_isClosed_basic Aᶜ).isCompact.image (continuous_ultrafilter_extend s)).isClosed
  have he (n : ℕ) : E (pure n) = s n :=
    congrFun (ultrafilter_extend_extends s) n
  have h1 : closure (s '' A) ⊆ E '' U := by
    apply closure_minimal _ hU
    rintro x ⟨n, hn, rfl⟩
    exact ⟨pure n, by simpa [U, Ultrafilter.mem_pure] using hn, he n⟩
  have h2 : closure (s '' Aᶜ) ⊆ E '' V := by
    apply closure_minimal _ hV
    rintro x ⟨n, hn, rfl⟩
    exact ⟨pure n, by simpa [V, Ultrafilter.mem_pure] using hn, he n⟩
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, hax⟩ := h1 hx
  obtain ⟨b, hb, hbx⟩ := h2 hy
  have hab : a = b := hs (hax.trans hbx.symm)
  subst b
  exact (Ultrafilter.compl_mem_iff_not_mem.mp hb) ha

theorem full_trace_iff_injective_extend (hb : ClopenBasis (X := X)) (s : ℕ → X) :
    FullTrace s ↔ Function.Injective (Ultrafilter.extend s) :=
  ⟨full_trace_injective_extend s, fun h =>
    (full_trace_iff_disjoint_closures hb s).mpr (extend_disjoint_closures s h)⟩

/-- Any continuous injection from beta N is determined by its restriction
to the dense principal ultrafilters. -/
theorem ultrafilter_copy_iff_full_trace (hb : ClopenBasis (X := X)) :
    (∃ f : Ultrafilter ℕ → X, Continuous f ∧ Function.Injective f) ↔
      ∃ s : ℕ → X, FullTrace s := by
  constructor
  · rintro ⟨f, hf, hi⟩
    let s : ℕ → X := fun n => f (pure n)
    have he : Ultrafilter.extend s = f := by
      apply Continuous.ext_on denseRange_pure (continuous_ultrafilter_extend s) hf
      rintro _ ⟨n, rfl⟩
      exact congrFun (ultrafilter_extend_extends s) n
    exact ⟨s, (full_trace_iff_injective_extend hb s).mpr (he.symm ▸ hi)⟩
  · rintro ⟨s, hs⟩
    exact ⟨Ultrafilter.extend s, continuous_ultrafilter_extend s,
      full_trace_injective_extend s hs⟩

/-- Exact reformulation of the zero-dimensional obstruction:
neither an injective convergent sequence nor a beta-N copy. -/
theorem efimov_trace_reduction (hb : ClopenBasis (X := X)) :
    ((∀ s : ℕ → X, Function.Injective s → ¬ ∃ x, Converges s x) ∧
      ¬ ∃ f : Ultrafilter ℕ → X, Continuous f ∧ Function.Injective f) ↔
    ((∀ s : ℕ → X, Function.Injective s → ∃ U : Set X, IsClopen U ∧ Splits s U) ∧
      ∀ s : ℕ → X, ¬ FullTrace s) := by
  classical
  rw [ultrafilter_copy_iff_full_trace hb]
  constructor
  · rintro ⟨hn, ht⟩
    refine ⟨?_, fun s hs => ht ⟨s, hs⟩⟩
    intro s hi
    by_contra h
    apply hn s hi
    apply (no_split_iff_converges hb s).mp
    exact fun U hU hs => h ⟨U, hU, hs⟩
  · rintro ⟨hn, ht⟩
    refine ⟨?_, ?_⟩
    · intro s hi hs
      obtain ⟨U, hU, hu⟩ := hn s hi
      exact (no_split_iff_converges hb s).mpr hs U hU hu
    · rintro ⟨s, hs⟩
      exact ht s hs

end EfimovBridge
#print axioms full_trace_iff_injective_extend
#print axioms ultrafilter_copy_iff_full_trace
#print axioms efimov_trace_reduction
end TopologyTransfers


namespace TopologyTransfers

section FiniteTrace
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- Finite tests of full trace cannot distinguish any injective sequence
in a compact Hausdorff space with a clopen basis from a beta-N sequence. -/
theorem finite_trace_realized (hb : ClopenBasis (X := X)) (s : ℕ → X)
    (hi : Function.Injective s) (I J : Set ℕ)
    (hI : I.Finite) (hJ : J.Finite) (hd : Disjoint I J) :
    ∃ U : Set X, IsClopen U ∧
      (∀ n ∈ I, s n ∈ U) ∧ (∀ n ∈ J, s n ∉ U) := by
  have hdis : Disjoint (s '' I) (s '' J) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨i, hiI, rfl⟩ ⟨j, hjJ, he⟩
    have heq : j = i := hi he
    subst j
    exact Set.disjoint_left.mp hd hiI hjJ
  obtain ⟨U, hU, h1, h2⟩ := clopen_separator hb
    (hI.image s).isClosed (hJ.image s).isClosed hdis
  exact ⟨U, hU, fun n hn => h1 ⟨n, hn, rfl⟩,
    fun n hn hmem => h2 hmem ⟨n, hn, rfl⟩⟩

end FiniteTrace

section PairCountermodel

/-- An algebra of traces allowing finite exceptions to equality
on the pairs (2n,2n+1). This is a combinatorial countermodel, not
a construction of an Efimov compactum. -/
def PairTrace (A : Set ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, (2*n ∈ A ↔ 2*n+1 ∈ A)

theorem pairTrace_compl {A : Set ℕ} (h : PairTrace A) : PairTrace Aᶜ := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn => not_congr (hN n hn)⟩

theorem pairTrace_union {A B : Set ℕ} (hA : PairTrace A) (hB : PairTrace B) :
    PairTrace (A ∪ B) := by
  obtain ⟨N, hN⟩ := hA
  obtain ⟨M, hM⟩ := hB
  refine ⟨max N M, ?_⟩
  intro n hn
  exact or_congr (hN n ((le_max_left _ _).trans hn))
    (hM n ((le_max_right _ _).trans hn))

theorem pairTrace_finset (A : Finset ℕ) : PairTrace (A : Set ℕ) := by
  refine ⟨A.sup id + 1, ?_⟩
  intro n hn
  have h1 : 2*n ∉ A := by
    intro h
    have hle : 2*n ≤ A.sup id := Finset.le_sup (f := id) h
    omega
  have h2 : 2*n+1 ∉ A := by
    intro h
    have hle : 2*n+1 ≤ A.sup id := Finset.le_sup (f := id) h
    omega
  simp [h1, h2]

theorem pairTrace_not_full :
    ¬ PairTrace {n : ℕ | n % 2 = 0} := by
  rintro ⟨N, hN⟩
  have h := hN N le_rfl
  change (2*N) % 2 = 0 ↔ (2*N+1) % 2 = 0 at h
  omega

/-- Every trace on the even subsequence is realized by a saturated
set of pairs, although the entire algebra is proper. -/
theorem pairTrace_even_full (S : Set ℕ) :
    ∃ A : Set ℕ, PairTrace A ∧ ∀ n, 2*n ∈ A ↔ n ∈ S := by
  refine ⟨{m | m / 2 ∈ S}, ⟨0, ?_⟩, ?_⟩
  · intro n hn
    change (2*n)/2 ∈ S ↔ (2*n+1)/2 ∈ S
    have h : (2*n)/2 = (2*n+1)/2 := by omega
    rw [h]
  · intro n
    change (2*n)/2 ∈ S ↔ n ∈ S
    have h : (2*n)/2 = n := by omega
    rw [h]

end PairCountermodel
#print axioms finite_trace_realized
#print axioms pairTrace_finset
#print axioms pairTrace_not_full
#print axioms pairTrace_even_full
end TopologyTransfers
