import Mathlib
set_option warningAsError true
open Set

namespace M460SmallCode

theorem one_stage {H : Type*} [TopologicalSpace H]
    (K : Set H) (hK : IsCompact K) (C : ℕ → Set H)
    (hc : ∀ n, IsClosed (C n)) (ha : Antitone C)
    (h : K ∩ (⋂ n, C n) = ∅) :
    ∃ N, K ∩ C N = ∅ :=
  IsCompact.elim_directed_family_closed hK C hc h (Antitone.directed_ge ha)

theorem common_tail {H : Type*} [TopologicalSpace H]
    (K : Set H) (hK : IsCompact K) (C : ℕ → Set H)
    (hc : ∀ n, IsClosed (C n)) (ha : Antitone C)
    (h : ∀ n, (K ∩ C n).Nonempty) :
    (K ∩ ⋂ n, C n).Nonempty := by
  classical
  by_contra hn
  obtain ⟨n, he⟩ := one_stage K hK C hc ha
    (Set.not_nonempty_iff_eq_empty.mp hn)
  exact (Set.not_nonempty_iff_eq_empty.mpr he) (h n)

theorem closed_label_recovery {X H : Type*}
    [TopologicalSpace X] [TopologicalSpace H] [CompactSpace H]
    (K : X → Set H) (G : Set (X × H))
    (hg : IsClosed G) (hmem : ∀ q x, (q,x) ∈ G ↔ x ∈ K q)
    (B : Set (X × H)) (hB : B ⊆ G) (r : X)
    (hr : r ∈ closure (Prod.fst '' B)) :
    ∃ y ∈ K r, y ∈ closure (Prod.snd '' B) := by
  have hclosed : IsClosed (Prod.fst '' closure B) :=
    isClosedMap_fst_of_compactSpace _ isClosed_closure
  have hsub : closure (Prod.fst '' B) ⊆ Prod.fst '' closure B :=
    closure_minimal (Set.image_mono subset_closure) hclosed
  obtain ⟨⟨q,y⟩, hqy, heq⟩ := hsub hr
  change q = r at heq
  subst q
  have hyK : y ∈ K r := (hmem r y).mp (closure_minimal hB hg hqy)
  have hpre : closure B ⊆ Prod.snd ⁻¹' closure (Prod.snd '' B) := by
    apply closure_minimal
    · intro z hz
      exact subset_closure ⟨z, hz, rfl⟩
    · exact isClosed_closure.preimage continuous_snd
  exact ⟨y, hyK, hpre hqy⟩

def hit {X H : Type*} (K : X → Set H) (W : Set H) : Set X :=
  {q | (K q ∩ W).Nonempty}

/-- The SAME intersection code and the SAME anchor work in every row.
    Cardinal budgets are recovered separately by a union bound. -/
theorem common_code_rows {X H : Type*} (K : X → Set H)
    (W : ℕ → Set H) (D : ℕ → Set X) :
    hit K (⋂ n, W n) ∩ (⋃ n, D n) ⊆
      ⋃ n, hit K (W n) ∩ D n := by
  rintro q ⟨⟨x, hx, hw⟩, hd⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hd
  exact mem_iUnion.mpr ⟨n, ⟨⟨x, hx, mem_iInter.mp hw n⟩, hn⟩⟩

theorem common_code_countable_rows {X H : Type*} (K : X → Set H)
    (W : ℕ → Set H) (D : ℕ → Set X)
    (h : ∀ n, (hit K (W n) ∩ D n).Countable) :
    (hit K (⋂ n, W n) ∩ (⋃ n, D n)).Countable :=
  (Set.countable_iUnion h).mono (common_code_rows K W D)

/-- A cut containing every selected tail witness excludes its label
    from a union of negative observations. Prefix closure coverage
    is an explicit hypothesis, not inferred from the witness points. -/
theorem cut_free {X H I J : Type*} [TopologicalSpace X] [LinearOrder I]
    (K : X → Set H) (q : I → X) (x : I → H)
    (hx : ∀ i, x i ∈ K (q i)) (C : I → J → Set H)
    (ho : ∀ i j, IsOpen {r | K r ⊆ (C i j)ᶜ})
    (hp : ∀ i, closure {r | ∃ k, k < i ∧ q k = r} ⊆
      ⋃ j, {r | K r ⊆ (C i j)ᶜ})
    (ht : ∀ i k, i ≤ k → ∀ j, x k ∈ C i j) :
    ∀ i, Disjoint (closure {r | ∃ k, k < i ∧ q k = r})
      (closure {r | ∃ k, i ≤ k ∧ q k = r}) := by
  intro i
  let U : Set X := ⋃ j, {r | K r ⊆ (C i j)ᶜ}
  have hU : IsOpen U := isOpen_iUnion (ho i)
  have htail : {r | ∃ k, i ≤ k ∧ q k = r} ⊆ Uᶜ := by
    rintro r ⟨k, hk, rfl⟩ hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq
    exact hj (hx k) (ht i k hk j)
  have hcl := closure_minimal htail hU.isClosed_compl
  exact Set.disjoint_left.mpr (fun _ hpre hpost => hcl hpost (hp i hpre))

section TailIdeal

variable {I N : Type*}

/-- The finite-pattern family at each cutoff in the independent-family
    construction. Refinement is supplied by concatenating disjoint patterns. -/
def tailBad (cells : I → Set (Set N)) (E : Set N) : Prop :=
  ∀ i, ∃ C ∈ cells i, (E ∩ C).Finite

theorem tailBad_mono (cells : I → Set (Set N)) {E F : Set N}
    (hEF : E ⊆ F) (hF : tailBad cells F) : tailBad cells E := by
  intro i
  obtain ⟨C, hc, hf⟩ := hF i
  exact ⟨C, hc, hf.subset (fun _ hx => ⟨hEF hx.1, hx.2⟩)⟩

theorem tailBad_union (cells : I → Set (Set N))
    (hrefine : ∀ i C, C ∈ cells i →
      ∃ j, ∀ D ∈ cells j, ∃ R ∈ cells i, R ⊆ C ∩ D)
    {E F : Set N} (hE : tailBad cells E) (hF : tailBad cells F) :
    tailBad cells (E ∪ F) := by
  intro i
  obtain ⟨C, hc, he⟩ := hE i
  obtain ⟨j, hj⟩ := hrefine i C hc
  obtain ⟨D, hd, hf⟩ := hF j
  obtain ⟨R, hr, hsub⟩ := hj D hd
  refine ⟨R, hr, (he.union hf).subset ?_⟩
  rintro x ⟨hx, hxR⟩
  rcases hx with hxE | hxF
  · exact Or.inl ⟨hxE, (hsub hxR).1⟩
  · exact Or.inr ⟨hxF, (hsub hxR).2⟩

theorem tailBad_finite (cells : I → Set (Set N))
    (hne : ∀ i, (cells i).Nonempty) {E : Set N} (he : E.Finite) :
    tailBad cells E := by
  intro i
  obtain ⟨C, hc⟩ := hne i
  exact ⟨C, hc, he.subset (fun _ hx => hx.1)⟩

theorem tailGood_of_not_bad (cells : I → Set (Set N)) (E : Set N)
    (h : ¬ tailBad cells E) :
    ∃ i, ∀ C ∈ cells i, (E ∩ C).Infinite := by
  classical
  by_contra hn
  apply h
  intro i
  by_contra hnone
  apply hn
  refine ⟨i, ?_⟩
  intro C hc hf
  exact hnone ⟨C, hc, hf⟩

/-- Removing finitely many bad sets from a good finite Boolean cell
    cannot make it finite; this is the filter-propriety kernel. -/
theorem good_cell_minus_bad (cells : I → Set (Set N))
    (hne : ∀ i, (cells i).Nonempty)
    (hrefine : ∀ i C, C ∈ cells i →
      ∃ j, ∀ D ∈ cells j, ∃ R ∈ cells i, R ⊆ C ∩ D)
    {D E : Set N} (hD : ¬ tailBad cells D) (hE : tailBad cells E) :
    (D \ E).Infinite := by
  classical
  intro hf
  apply hD
  have hsmall := tailBad_finite cells hne hf
  apply tailBad_mono cells _ (tailBad_union cells hrefine hE hsmall)
  intro x hx
  by_cases hxe : x ∈ E
  · exact Or.inl hxe
  · exact Or.inr ⟨hx, hxe⟩

end TailIdeal

/-- A compact carrier specified by all closed constraints whose label
    conditions are open is upper semicontinuous. Finite recovery is on H. -/
theorem constraints_upper_open {X H I : Type*}
    [TopologicalSpace X] [TopologicalSpace H] [CompactSpace H]
    (C : I → Set H) (U : I → Set X)
    (hc : ∀ i, IsClosed (C i)) (hu : ∀ i, IsOpen (U i))
    (O : Set H) (hO : IsOpen O) :
    IsOpen {q | (⋂ i : {i // q ∈ U i}, C i.val) ⊆ O} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  change (⋂ i : {i // q ∈ U i}, C i.val) ⊆ O at hq
  have hdis : Oᶜ ∩ (⋂ i : {i // q ∈ U i}, C i.val) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    exact hz.1 (hq hz.2)
  obtain ⟨s, hs⟩ := hO.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun i : {i // q ∈ U i} => C i.val) (fun i => hc i.val) hdis
  let W : Set X := ⋂ i ∈ s, U i.val
  have hWo : IsOpen W := isOpen_biInter_finset (fun i _ => hu i.val)
  have hqW : q ∈ W := mem_iInter.mpr
    (fun i => mem_iInter.mpr (fun _ => i.property))
  apply Filter.mem_of_superset (hWo.mem_nhds hqW)
  intro r hr
  change (⋂ i : {i // r ∈ U i}, C i.val) ⊆ O
  intro z hz
  by_contra hzo
  have hz' : z ∈ Oᶜ ∩ (⋂ i ∈ s, C i.val) := by
    refine ⟨hzo, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    exact mem_iInter.mp hz ⟨i.val, mem_iInter.mp (mem_iInter.mp hr i) hi⟩
  rw [hs] at hz'
  exact hz'

end M460SmallCode

#print axioms M460SmallCode.one_stage
#print axioms M460SmallCode.common_tail
#print axioms M460SmallCode.closed_label_recovery
#print axioms M460SmallCode.common_code_rows
#print axioms M460SmallCode.common_code_countable_rows
#print axioms M460SmallCode.cut_free

#print axioms M460SmallCode.tailBad_mono
#print axioms M460SmallCode.tailBad_union
#print axioms M460SmallCode.tailBad_finite
#print axioms M460SmallCode.tailGood_of_not_bad
#print axioms M460SmallCode.good_cell_minus_bad
#print axioms M460SmallCode.constraints_upper_open
