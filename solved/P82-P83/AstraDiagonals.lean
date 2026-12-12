import Mathlib

open Set Filter Topology
namespace AstraDiagonals

/-- The escaping sequence of noninterior points in P82 cannot exist. -/
theorem interior_diagonal {X : Type*} [TopologicalSpace X] [T2Space X]
    [FrechetUrysohnSpace X] (x : X) (F : ℕ → Set X) (hm : Monotone F)
    (hc : ∀ g : ℕ → X, Tendsto g atTop (𝓝 x) →
      ∃ i, ∀ N, ∃ n ≥ N, g n ∈ F i)
    (y : ℕ → X) (hy : Tendsto y atTop (𝓝 x)) (hne : ∀ n, y n ≠ x) :
    ∃ n, y n ∈ interior (F n) := by
  classical
  by_contra! hn
  choose V W hv hw hyv hxw hd using fun n => t2_separation (hne n)
  let H := ⋃ n, V n \ F n
  have hcl : x ∈ closure H := by
    apply isClosed_closure.mem_of_tendsto hy
    apply Eventually.of_forall
    intro n
    rw [mem_closure_iff]
    intro U hu hyu
    by_contra h
    apply hn n
    rw [mem_interior_iff_mem_nhds]
    apply mem_of_superset (inter_mem (hu.mem_nhds hyu) ((hv n).mem_nhds (hyv n)))
    intro z hz
    by_contra hz'
    exact h ⟨z,hz.1,mem_iUnion.mpr ⟨n,hz.2,hz'⟩⟩
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp hcl
  obtain ⟨i,hi⟩ := hc g ht
  have he : ∀ᶠ k in atTop, ∀ j : Fin i, g k ∈ W j :=
    eventually_all.mpr fun j => ht.eventually ((hw j).mem_nhds (hxw j))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨k,hk,hki⟩ := hi N
  obtain ⟨n,hnv,hnf⟩ := mem_iUnion.mp (hg k)
  rcases lt_or_ge n i with h|h
  · exact Set.disjoint_left.mp (hd n) hnv (hN k hk ⟨n,h⟩)
  · exact hnf (hm h hki)

/-- Given a column nonisolated in each relevant projection, hit every listed
label with a single compactly supported set finite on each column. -/
theorem column_diagonal {A : Type*} [MetricSpace A] (a : A)
    (L : ℕ → Set (A × ℕ))
    (h : ∀ n, a ∈ closure ((Prod.fst '' L n) \ {a})) :
    ∃ E : Set (A × ℕ), (∃ C : Set A, IsCompact C ∧ Prod.fst '' E ⊆ C) ∧
      (∀ b, {k : ℕ | (b,k) ∈ E}.Finite) ∧
      (∀ k, (a,k) ∉ E) ∧ ∀ n, (L n ∩ E).Nonempty := by
  obtain ⟨V,hV,ha⟩ := (𝓝 a).exists_antitone_basis
  have hp : ∀ n, ∃ z ∈ L n, z.1 ≠ a ∧ z.1 ∈ V n := by
    intro n
    have hv : V n ∈ 𝓝 a := hV.mem_iff.mpr ⟨n,trivial,subset_rfl⟩
    obtain ⟨b,hb,⟨z,hz,rfl⟩,hne⟩ := mem_closure_iff_nhds.mp (h n) (V n) hv
    exact ⟨z,hz,hne,hb⟩
  choose z hz hne hv using hp
  have ht : Tendsto (fun n => (z n).1) atTop (𝓝 a) := by
    apply tendsto_def.mpr
    intro U hu
    obtain ⟨i,_,hi⟩ := hV.mem_iff.mp hu
    exact eventually_atTop.mpr ⟨i,fun n hni => hi (ha hni (hv n))⟩
  have hmiss : ∀ k, (a,k) ∉ range z := by
    rintro k ⟨n,hn⟩
    exact hne n (congrArg Prod.fst hn)
  refine ⟨range z, ⟨_,ht.isCompact_insert_range,?_⟩,?_,hmiss,
    fun n => ⟨z n,hz n,mem_range_self n⟩⟩
  · rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact Or.inr ⟨n,rfl⟩
  · intro b
    by_cases hba : b = a
    · subst b
      exact Set.finite_empty.subset fun k hk => (hmiss k hk).elim
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds
        (show a ∈ ({b} : Set A)ᶜ from Ne.symm hba)))
    apply ((Set.finite_Iio N).image fun n => (z n).2).subset
    rintro k ⟨n,hn⟩
    refine ⟨n,?_,congrArg Prod.snd hn⟩
    exact lt_of_not_ge fun hle => hN n hle (congrArg Prod.fst hn)

#print axioms interior_diagonal
#print axioms column_diagonal

open TopologicalSpace

/-- The exceptional set can be chosen against any countable family of traces,
including families with no relevant labels or only finitely many. -/
theorem no_column_synchronization {A I : Type*} [MetricSpace A]
    [SecondCountableTopology A] [Uncountable A] [Countable I]
    (L : I → Set (A × ℕ)) :
    ∃ (a : A) (E : Set (A × ℕ)), (∃ C : Set A, IsCompact C ∧ Prod.fst '' E ⊆ C) ∧
      (∀ b, {k : ℕ | (b,k) ∈ E}.Finite) ∧ (∀ k, (a,k) ∉ E) ∧
      ∀ i, a ∈ Prod.fst '' L i → (L i ∩ E).Nonempty := by
  classical
  let B (i : I) := Prod.fst '' L i
  let T (i : I) (U : countableBasis A) := {a ∈ B i | U.val ∩ B i = {a}}
  have hc : (⋃ i, ⋃ U, T i U).Countable := by
    apply Set.countable_iUnion
    intro i
    apply Set.countable_iUnion
    intro U
    apply Set.Subsingleton.countable
    intro a ha b hb
    exact Set.singleton_injective (ha.2.symm.trans hb.2)
  obtain ⟨a,ha⟩ : ∃ a, a ∉ ⋃ i, ⋃ U, T i U := by
    by_contra! h
    exact Set.not_countable_univ (hc.mono fun a _ => h a)
  have hcl (i : I) (hi : a ∈ B i) : a ∈ closure (B i \ {a}) := by
    rw [mem_closure_iff]
    intro V hv hav
    obtain ⟨U,hu,hau,huv⟩ := (isBasis_countableBasis A).mem_nhds_iff.mp (hv.mem_nhds hav)
    by_contra hn
    apply ha
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨U,hu⟩,hi,?_⟩⟩
    apply Subset.antisymm
    · intro b hb
      by_contra hba
      exact hn ⟨b,huv hb.1,hb.2,hba⟩
    · exact singleton_subset_iff.mpr ⟨hau,hi⟩
  let J := {i : I // a ∈ B i}
  by_cases hJ : Nonempty J
  · obtain ⟨e,he⟩ := exists_surjective_nat J
    obtain ⟨E,hc',hf,hm,hh⟩ := column_diagonal a (fun n => L (e n).val)
      (fun n => hcl _ (e n).property)
    refine ⟨a,E,hc',hf,hm,?_⟩
    intro i hi
    obtain ⟨n,hn⟩ := he ⟨i,hi⟩
    simpa only [hn] using hh n
  · refine ⟨a,∅,⟨∅,isCompact_empty,by simp⟩,by simp,by simp,?_⟩
    exact fun i hi => (hJ ⟨⟨i,hi⟩⟩).elim

#print axioms no_column_synchronization

variable {X : Type*} [TopologicalSpace X]

def minimalAt (x : X) (P F : Set (Set X)) : Prop :=
  F.Finite ∧ F ⊆ P ∧ x ∈ interior (⋃₀ F) ∧
    ∀ H ⊂ F, x ∉ interior (⋃₀ H)

/-- Count the finite minimal covers of some neighborhood, with the
neighborhood itself allowed to vary over all neighborhoods of x. -/
theorem minimal_countable [FrechetUrysohnSpace X] (x : X) (P : Set (Set X))
    (hp : ∀ y, {A ∈ P | y ∈ A}.Countable) :
    {F | minimalAt x P F}.Countable := by
  classical
  let T (n : ℕ) (H : Set (Set X)) :=
    {F | minimalAt x P F ∧ H ⊆ F ∧ (F \ H).ncard < n}
  have h : ∀ n H, (T n H).Countable := by
    intro n
    induction n with
    | zero =>
      intro H
      exact Set.countable_empty.mono fun _ hF => (Nat.not_lt_zero _ hF.2.2).elim
    | succ n ih =>
      intro H
      by_cases hx : x ∈ interior (⋃₀ H)
      · apply (Set.countable_singleton H).mono
        intro F hF
        by_contra hn
        exact hF.1.2.2.2 H ⟨hF.2.1,fun hf => hn (Subset.antisymm hf hF.2.1)⟩ hx
      have hcl : x ∈ closure (⋃₀ H)ᶜ := by
        rwa [closure_compl]
      obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp hcl
      let S := ⋃ k, {A ∈ P | g k ∈ A}
      have hs : S.Countable := countable_iUnion fun k => hp (g k)
      apply (hs.biUnion (fun A _ => ih (insert A H))).mono
      intro F hF
      obtain ⟨k,hk⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp hF.1.2.2.1)).exists
      obtain ⟨A,hA,hkA⟩ := mem_sUnion.mp hk
      have hAH : A ∈ F \ H := ⟨hA,fun ha => hg k (mem_sUnion.mpr ⟨A,ha,hkA⟩)⟩
      refine mem_iUnion₂.mpr ⟨A,mem_iUnion.mpr ⟨k,hF.1.2.1 hA,hkA⟩,hF.1,
        insert_subset hA hF.2.1,?_⟩
      have he : F \ insert A H = (F \ H) \ {A} := by ext; simp; tauto
      rw [he]
      exact lt_of_lt_of_le (ncard_diff_singleton_lt_of_mem hAH hF.1.1.diff)
        (Nat.le_of_lt_succ hF.2.2)
  apply (countable_iUnion fun n => h n ∅).mono
  intro F hf
  exact mem_iUnion.mpr ⟨_,hf,empty_subset _,Nat.lt_succ_self _⟩

theorem essential_incidence_countable [FrechetUrysohnSpace X] (x : X) (P : Set (Set X))
    (hp : ∀ y, {A ∈ P | y ∈ A}.Countable) :
    {A ∈ P | x ∈ A ∨ ∃ F, minimalAt x P F ∧ A ∈ F}.Countable := by
  apply ((hp x).union ((minimal_countable x P hp).sUnion (fun _ h => h.1.countable))).mono
  rintro A ⟨ha,hx|⟨F,hf,hA⟩⟩
  · exact Or.inl ⟨ha,hx⟩
  · exact Or.inr (mem_sUnion.mpr ⟨F,hf,hA⟩)

#print axioms minimal_countable
#print axioms essential_incidence_countable
end AstraDiagonals
