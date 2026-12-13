import Mathlib

open Set

namespace M1591
set_option autoImplicit false
set_option warningAsError true

/-- Increasing divergence indices diagonalize a countable collection of
requirements. F consists of the offshoots of the chosen main branch. -/
theorem offshoot_diagonal {T : Type*} (F S : ℕ → Set T)
    (h : ∀ i k : ℕ, ∃ n ≥ k, ∃ t ∈ F n, t ∈ S i) :
    ∃ l : ℕ → ℕ, ∃ d : ℕ → T, StrictMono l ∧
      (∀ i, d i ∈ F (l i)) ∧ (∀ i, d i ∈ S i) := by
  classical
  choose n hn t htF htS using h
  let b : ℕ → ℕ := Nat.rec 0 (fun i k => n i k + 1)
  let l : ℕ → ℕ := fun i => n i (b i)
  let d : ℕ → T := fun i => t i (b i)
  refine ⟨l,d,strictMono_nat_of_lt_succ ?_,?_,?_⟩
  · intro i
    have hh : l i + 1 ≤ l (i+1) := hn (i+1) (b (i+1))
    omega
  · intro i
    exact htF i (b i)
  · intro i
    exact htS i (b i)

/-- An arbitrary other branch visits at most one offshoot of the main
branch. Therefore an increasing-divergence diagonal meets it at most once. -/
theorem diagonal_branch_finite {T : Type*} (F : ℕ → Set T) (B : Set T)
    (hB : ∀ i j, (B ∩ F i).Nonempty → (B ∩ F j).Nonempty → i = j)
    (l : ℕ → ℕ) (hl : StrictMono l) (d : ℕ → T)
    (hd : ∀ i, d i ∈ F (l i)) :
    (B ∩ range d).Finite := by
  classical
  by_cases h : (B ∩ range d).Nonempty
  · obtain ⟨x,hx,⟨i,rfl⟩⟩ := h
    apply (finite_singleton (d i)).subset
    rintro y ⟨hy,⟨j,rfl⟩⟩
    have he : l j = l i :=
      hB _ _ ⟨d j,hy,hd j⟩ ⟨d i,hx,hd i⟩
    exact mem_singleton_iff.mpr (congrArg d (hl.injective he))
  · have he : B ∩ range d = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [he]
    exact finite_empty

/-- No finite union of eligible network members covers an infinite
branch if each eligible member has finite intersection with it. -/
theorem finite_network_fails {T : Type*} (B U : Set T) (N : ℕ → Set T)
    (hB : B.Infinite) (hbad : ∀ i, N i ⊆ U → (B ∩ N i).Finite)
    (I : Finset ℕ) (hI : ∀ i ∈ I, N i ⊆ U) :
    ¬ B ⊆ ⋃ i ∈ I, N i := by
  classical
  intro hcov
  have hf : (⋃ i ∈ I, B ∩ N i).Finite :=
    I.finite_toSet.biUnion (fun i hi => hbad i (hI i hi))
  apply hB
  apply hf.subset
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨hiI,hiN⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hiI,hx,hiN⟩⟩

/-- A compact set of isolated points is finite, by the actual finite
subcover of singleton neighbourhoods. -/
theorem compact_isolated_finite {X : Type*} [TopologicalSpace X]
    (S : Set X) (hS : IsCompact S) (ho : ∀ x ∈ S, IsOpen ({x} : Set X)) :
    S.Finite := by
  classical
  let U : S → Set X := fun x => {x.val}
  have hU : ∀ x : S, IsOpen (U x) := fun x => ho x.val x.property
  have hc : S ⊆ ⋃ x, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_singleton x⟩
  obtain ⟨I,hI⟩ := hS.elim_finite_subcover U hU hc
  apply (I.finite_toSet.image (fun x : S => x.val)).subset
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hI hx)
  obtain ⟨hiI,hix⟩ := mem_iUnion.mp hi
  exact ⟨i,hiI,(mem_singleton_iff.mp hix).symm⟩

/-- The one-deletion-per-fibre neighbourhood rule makes every selector
avoiding p closed. Finite fibres then force every compact subset finite. -/
theorem compact_finite_of_selectors {X Y : Type*} [TopologicalSpace X]
    (q : X → Y) (p : X)
    (hfin : ∀ y, (q ⁻¹' {y}).Finite)
    (hiso : ∀ x ≠ p, IsOpen ({x} : Set X))
    (hclosed : ∀ S : Set X, p ∉ S → InjOn q S → IsClosed S)
    (K : Set X) (hK : IsCompact K) : K.Finite := by
  classical
  let L : Set Y := q '' (K \ {p})
  have hex (y : L) : ∃ x ∈ K \ {p}, q x = y.val := y.property
  choose s hs hq using hex
  let S : Set X := range s
  have hSK : S ⊆ K := by
    rintro x ⟨y,rfl⟩
    exact (hs y).1
  have hp : p ∉ S := by
    rintro ⟨y,hy⟩
    exact (hs y).2 (mem_singleton_iff.mpr hy)
  have hinj : InjOn q S := by
    rintro x ⟨y,rfl⟩ z ⟨w,rfl⟩ he
    exact congrArg s (Subtype.ext ((hq y).symm.trans (he.trans (hq w))))
  have hSc : IsCompact S := hK.of_isClosed_subset (hclosed S hp hinj) hSK
  have hSf : S.Finite := by
    apply compact_isolated_finite S hSc
    intro x hx
    apply hiso x
    intro he
    exact hp (by simpa only [he] using hx)
  have hL : L.Finite := by
    apply (hSf.image q).subset
    intro y hy
    exact ⟨s ⟨y,hy⟩,mem_range_self _,hq ⟨y,hy⟩⟩
  have hF : (⋃ y ∈ L, q ⁻¹' {y}).Finite :=
    hL.biUnion (fun y _ => hfin y)
  apply ((finite_singleton p).union hF).subset
  intro x hx
  by_cases he : x = p
  · exact Or.inl (mem_singleton_iff.mpr he)
  · exact Or.inr (mem_iUnion.mpr ⟨q x,mem_iUnion.mpr
      ⟨⟨x,⟨hx,he⟩,rfl⟩,rfl⟩⟩)

#print axioms offshoot_diagonal
#print axioms diagonal_branch_finite
#print axioms finite_network_fails
#print axioms compact_isolated_finite
#print axioms compact_finite_of_selectors
end M1591
