import Mathlib

namespace PsiCompression
open Set
universe u
variable {A : Type u} (arm : A → Set ℕ)

def tail (a : A) (n : ℕ) : Set (Sum ℕ A) :=
  {Sum.inr a} ∪ Sum.inl '' {k | k ∈ arm a ∧ n ≤ k}

def psiTopology : TopologicalSpace (Sum ℕ A) where
  IsOpen U := ∀ a : A, Sum.inr a ∈ U → ∃ n, tail arm a n ⊆ U
  isOpen_univ := by
    intro a _
    exact ⟨0,subset_univ _⟩
  isOpen_inter U V hU hV := by
    intro a ha
    obtain ⟨n,hn⟩ := hU a ha.1
    obtain ⟨m,hm⟩ := hV a ha.2
    refine ⟨max n m,?_⟩
    intro x hx
    rcases hx with hx | ⟨k,⟨hk,hkm⟩,rfl⟩
    · exact ⟨hn (Or.inl hx),hm (Or.inl hx)⟩
    · exact ⟨hn (Or.inr ⟨k,⟨hk,(le_max_left _ _).trans hkm⟩,rfl⟩),
        hm (Or.inr ⟨k,⟨hk,(le_max_right _ _).trans hkm⟩,rfl⟩)⟩
  isOpen_sUnion F hF := by
    intro a ha
    obtain ⟨U,hU,haU⟩ := mem_sUnion.mp ha
    obtain ⟨n,hn⟩ := hF U hU a haU
    exact ⟨n,fun x hx => mem_sUnion.mpr ⟨U,hU,hn hx⟩⟩

theorem tail_open (a : A) (n : ℕ) : @IsOpen (Sum ℕ A) (psiTopology arm) (tail arm a n) := by
  change ∀ b : A, Sum.inr b ∈ tail arm a n → ∃ m, tail arm b m ⊆ tail arm a n
  intro b hb
  rcases hb with hb | ⟨k,_,hk⟩
  · have h : b = a := Sum.inr.inj hb
    subst b
    exact ⟨n,Subset.rfl⟩
  · cases hk

theorem nat_open (k : ℕ) : @IsOpen (Sum ℕ A) (psiTopology arm) ({Sum.inl k} : Set (Sum ℕ A)) := by
  change ∀ a : A, Sum.inr a ∈ ({Sum.inl k} : Set (Sum ℕ A)) → ∃ n, _
  intro a h
  cases h

def StarCover {T : Type*} (E : Set T) (U : Set (Set T)) : Prop :=
  ∀ x : T, ∃ V ∈ U, x ∈ V ∧ (V ∩ E).Nonempty

def ClosedDiscrete {T : Type*} [TopologicalSpace T] (E : Set T) : Prop :=
  ∀ x : T, ∃ V : Set T, IsOpen V ∧ x ∈ V ∧ V ∩ E ⊆ {x}

def PropertyA {T : Type*} [TopologicalSpace T] : Prop :=
  ∀ U : Set (Set T), (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
    ∀ D : Set T, Dense D → ∃ E ⊆ D, ClosedDiscrete E ∧ StarCover E U

def TailCriterion : Prop :=
  ∀ cutoff : A → ℕ, ∃ E : Set ℕ,
    (∀ a, ∃ k ∈ E, k ∈ arm a ∧ cutoff a ≤ k) ∧
    ∀ a, ∃ n, ∀ k ∈ E, k ∈ arm a → k < n

theorem closedDiscrete_iff (E : Set ℕ) :
    @ClosedDiscrete (Sum ℕ A) (psiTopology arm) (Sum.inl '' E) ↔
    ∀ a, ∃ n, ∀ k ∈ E, k ∈ arm a → k < n := by
  letI : TopologicalSpace (Sum ℕ A) := psiTopology arm
  constructor
  · intro h a
    obtain ⟨V,hV,ha,hsub⟩ := h (Sum.inr a)
    change ∀ b : A, Sum.inr b ∈ V → ∃ n, tail arm b n ⊆ V at hV
    obtain ⟨n,hn⟩ := hV a ha
    refine ⟨n,?_⟩
    intro k hk hka
    by_contra hlt
    have hkV := hn (Or.inr ⟨k,⟨hka,by omega⟩,rfl⟩)
    have hh := hsub ⟨hkV,⟨k,hk,rfl⟩⟩
    cases hh
  · intro h x
    cases x with
    | inl k => exact ⟨{Sum.inl k},nat_open arm k,rfl,inter_subset_left⟩
    | inr a =>
      obtain ⟨n,hn⟩ := h a
      refine ⟨tail arm a n,tail_open arm a n,Or.inl rfl,?_⟩
      rintro x ⟨hx,⟨k,hk,rfl⟩⟩
      rcases hx with hx | ⟨l,⟨hl,hln⟩,he⟩
      · cases hx
      · have hkl := Sum.inl.inj he
        subst l
        exact False.elim ((not_lt_of_ge hln) (hn k hk hl))

theorem dense_nat (hinf : ∀ a n, ∃ k ∈ arm a, n ≤ k) :
    @Dense (Sum ℕ A) (psiTopology arm) (range (Sum.inl : ℕ → Sum ℕ A)) := by
  letI : TopologicalSpace (Sum ℕ A) := psiTopology arm
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  cases x with
  | inl k => exact ⟨Sum.inl k,hx,⟨k,rfl⟩⟩
  | inr a =>
    change ∀ b : A, Sum.inr b ∈ U → ∃ n, tail arm b n ⊆ U at hU
    obtain ⟨n,hn⟩ := hU a hx
    obtain ⟨k,hk,hkn⟩ := hinf a n
    exact ⟨Sum.inl k,hn (Or.inr ⟨k,⟨hk,hkn⟩,rfl⟩),⟨k,rfl⟩⟩

theorem dense_contains_nat (D : Set (Sum ℕ A)) (hD : @Dense (Sum ℕ A) (psiTopology arm) D) (k : ℕ) :
    Sum.inl k ∈ D := by
  letI : TopologicalSpace (Sum ℕ A) := psiTopology arm
  have h := mem_closure_iff.mp (hD (Sum.inl k)) _ (nat_open arm k) rfl
  obtain ⟨x,hx,hxD⟩ := h
  have he : x = Sum.inl k := hx
  rwa [he] at hxD

/-- Exact tail compression of the star property, including recovery of the
uncovered isolated points. Almost disjointness is needed for Hausdorffness,
not for the equivalence. -/
theorem propertyA_iff_tail (hinf : ∀ a n, ∃ k ∈ arm a, n ≤ k) :
    @PropertyA (Sum ℕ A) (psiTopology arm) ↔ TailCriterion arm := by
  letI : TopologicalSpace (Sum ℕ A) := psiTopology arm
  classical
  constructor
  · intro h cut
    let U : Set (Set (Sum ℕ A)) :=
      range (fun a => tail arm a (cut a)) ∪ range (fun k : ℕ => ({Sum.inl k} : Set (Sum ℕ A)))
    have ho : ∀ V ∈ U, IsOpen V := by
      rintro V (⟨a,rfl⟩ | ⟨k,rfl⟩)
      · exact tail_open arm a _
      · exact nat_open arm k
    have hu : ⋃₀ U = univ := by
      apply eq_univ_of_forall
      intro x
      cases x with
      | inl k => exact mem_sUnion.mpr ⟨_,Or.inr ⟨k,rfl⟩,rfl⟩
      | inr a => exact mem_sUnion.mpr ⟨_,Or.inl ⟨a,rfl⟩,Or.inl rfl⟩
    obtain ⟨F,hF,hcd,hstar⟩ := h U ho hu _ (dense_nat arm hinf)
    let E : Set ℕ := Sum.inl ⁻¹' F
    have he : Sum.inl '' E = F := by
      ext x
      constructor
      · rintro ⟨k,hk,rfl⟩
        exact hk
      · intro hx
        obtain ⟨k,rfl⟩ := hF hx
        exact ⟨k,hx,rfl⟩
    refine ⟨E,?_,(closedDiscrete_iff arm E).mp (by rw [he]; exact hcd)⟩
    intro a
    obtain ⟨V,hV,ha,⟨x,hx,hxF⟩⟩ := hstar (Sum.inr a)
    rcases hV with ⟨b,rfl⟩ | ⟨k,rfl⟩
    · have hab : a = b := by
        rcases ha with ha | ⟨l,_,hl⟩
        · exact Sum.inr.inj ha
        · cases hl
      subst b
      obtain ⟨k,rfl⟩ := hF hxF
      rcases hx with hx | ⟨l,hl,heq⟩
      · cases hx
      · have heq' := Sum.inl.inj heq
        subst l
        exact ⟨k,hxF,hl⟩
    · cases ha
  · intro h U ho hu D hD
    have ha : ∀ a : A, ∃ V ∈ U, Sum.inr a ∈ V := by
      intro a
      exact mem_sUnion.mp (by rw [hu]; exact mem_univ _)
    choose V hVU haV using ha
    have hcut : ∀ a, ∃ n, tail arm a n ⊆ V a := by
      intro a
      have hv := ho (V a) (hVU a)
      change ∀ b : A, Sum.inr b ∈ V a → ∃ n, tail arm b n ⊆ V a at hv
      exact hv a (haV a)
    choose cut hcut using hcut
    obtain ⟨E,hhit,hfin⟩ := h cut
    let F : Set ℕ := E ∪ {k | ¬ ∃ W ∈ U, Sum.inl k ∈ W ∧ (W ∩ (Sum.inl '' E)).Nonempty}
    have hVhit : ∀ a, (V a ∩ (Sum.inl '' E)).Nonempty := by
      intro a
      obtain ⟨k,hk,hka,hkn⟩ := hhit a
      exact ⟨Sum.inl k,hcut a (Or.inr ⟨k,⟨hka,hkn⟩,rfl⟩),⟨k,hk,rfl⟩⟩
    refine ⟨Sum.inl '' F,?_,(closedDiscrete_iff arm F).mpr ?_,?_⟩
    · rintro _ ⟨k,_,rfl⟩
      exact dense_contains_nat arm D hD k
    · intro a
      obtain ⟨n,hn⟩ := hfin a
      refine ⟨max n (cut a),?_⟩
      intro k hk hka
      rcases hk with hk | hk
      · exact (hn k hk hka).trans_le (le_max_left _ _)
      · by_contra hlt
        apply hk
        exact ⟨V a,hVU a,hcut a (Or.inr ⟨k,⟨hka,by omega⟩,rfl⟩),hVhit a⟩
    · intro x
      have hsub : (Sum.inl : ℕ → Sum ℕ A) '' E ⊆ Sum.inl '' F :=
        image_subset _ (fun _ hk => Or.inl hk)
      cases x with
      | inr a =>
        obtain ⟨z,hz,hzE⟩ := hVhit a
        exact ⟨V a,hVU a,haV a,⟨z,hz,hsub hzE⟩⟩
      | inl k =>
        by_cases hk : ∃ W ∈ U, Sum.inl k ∈ W ∧ (W ∩ (Sum.inl '' E)).Nonempty
        · obtain ⟨W,hW,hkW,z,hz,hzE⟩ := hk
          exact ⟨W,hW,hkW,⟨z,hz,hsub hzE⟩⟩
        · obtain ⟨W,hW,hkW⟩ := mem_sUnion.mp (show Sum.inl k ∈ ⋃₀ U by rw [hu]; trivial)
          exact ⟨W,hW,hkW,⟨Sum.inl k,hkW,⟨k,Or.inr hk,rfl⟩⟩⟩

#print axioms psiTopology
#print axioms closedDiscrete_iff
#print axioms dense_nat
#print axioms propertyA_iff_tail
end PsiCompression
