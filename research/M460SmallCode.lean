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

end M460SmallCode

#print axioms M460SmallCode.one_stage
#print axioms M460SmallCode.common_tail
#print axioms M460SmallCode.closed_label_recovery
#print axioms M460SmallCode.common_code_rows
#print axioms M460SmallCode.common_code_countable_rows
#print axioms M460SmallCode.cut_free
