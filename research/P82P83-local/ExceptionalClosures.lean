import P82P83NetworkCompression

open Set Filter Topology NetworkCompression
namespace ExceptionalClosures
universe u
variable {X : Type u} [TopologicalSpace X]

def PointCountable (P : Set (Set X)) : Prop :=
  ∀ x, {A ∈ P | x ∈ A}.Countable

def regularShrink (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U

def active (B : Set X) (P : Set (Set X)) : Set (Set X) :=
  {A ∈ P | (A ∩ B).Nonempty}

noncomputable def trim (B A : Set X) : Set X := by
  classical
  exact if (A ∩ B).Nonempty then closure A else closure A \ B

theorem subset_trim (B A : Set X) : A ⊆ trim B A := by
  classical
  unfold trim
  split_ifs with h
  · exact subset_closure
  · intro x hx
    exact ⟨subset_closure hx, fun hb => h ⟨x,hx,hb⟩⟩

theorem trim_subset_closure (B A : Set X) : trim B A ⊆ closure A := by
  classical
  unfold trim
  split_ifs
  · exact subset_rfl
  · exact diff_subset

omit [TopologicalSpace X] in
theorem countable_active (B : Set X) (P : Set (Set X))
    (hB : B.Countable) (hP : PointCountable P) : (active B P).Countable := by
  have hU : (⋃ x ∈ B, {A ∈ P | x ∈ A}).Countable :=
    hB.biUnion (fun x _ => hP x)
  refine Set.Countable.mono ?_ hU
  rintro A ⟨hA,x,hxA,hxB⟩
  exact mem_iUnion₂.mpr ⟨x,hxB,hA,hxA⟩

/-- Full closures are retained only for labels that already meet B.
All other labels lose the extra points of B without losing their original points. -/
theorem point_countable_trim (B : Set X) (P : Set (Set X))
    (hAct : (active B P).Countable)
    (hGood : ∀ x ∉ B, {C ∈ closure '' P | x ∈ C}.Countable) :
    PointCountable (trim B '' P) := by
  classical
  intro x
  by_cases hx : x ∈ B
  · refine Set.Countable.mono ?_ (hAct.image (trim B))
    rintro A ⟨⟨Q,hQP,rfl⟩,hA⟩
    refine ⟨Q,⟨hQP,?_⟩,rfl⟩
    by_contra hn
    simp only [trim,if_neg hn] at hA
    exact hA.2 hx
  · let S := {C ∈ closure '' P | x ∈ C}
    have hS : S.Countable := hGood x hx
    refine Set.Countable.mono ?_ (hS.union (hS.image (fun C => C \ B)))
    rintro A ⟨⟨Q,hQP,rfl⟩,hA⟩
    have hSQ : closure Q ∈ S := ⟨⟨Q,hQP,rfl⟩,trim_subset_closure B Q hA⟩
    by_cases h : (Q ∩ B).Nonempty
    · exact Or.inl (by simpa [trim,h] using hSQ)
    · exact Or.inr ⟨closure Q,hSQ,by simp [trim,h]⟩

/-- Recover a label with the actual visits in the original set A, not merely
in its closure. This matters when the closure is pruned. -/
theorem original_terms_closed_label (P : Set (Set X)) (hP : KNetwork P)
    (shrink : regularShrink X)
    (g : ℕ → X) (x : X) (hg : Tendsto g atTop (𝓝 x))
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ A ∈ P, x ∈ closure A ∧ closure A ⊆ U ∧ ∀ N, ∃ n ≥ N, g n ∈ A := by
  obtain ⟨V,hV,hxV,hVU⟩ := shrink x U hU hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.eventually (hV.mem_nhds hxV))
  let h := fun n : ℕ => g (n+N)
  have hconv : Tendsto h atTop (𝓝 x) := hg.comp (tendsto_add_atTop_nat N)
  let K := insert x (range h)
  have hKV : K ⊆ V := by
    rintro y (rfl | ⟨n,rfl⟩)
    · exact hxV
    · exact hN _ (by omega)
  obtain ⟨F,hF,hcov⟩ := hP K hconv.isCompact_insert_range V hV hKV
  have hfreq : ∀ M : ℕ, ∃ n ≥ M, ∃ A ∈ F, h n ∈ A := by
    intro M
    obtain ⟨A,hA,hh⟩ := mem_iUnion₂.mp (hcov (mem_insert_of_mem _ ⟨M,rfl⟩))
    exact ⟨M,le_rfl,A,hA,hh⟩
  obtain ⟨A,hA,hf⟩ := finite_often F (fun A n => h n ∈ A) hfreq
  have hxA : x ∈ closure A := by
    by_contra hn
    obtain ⟨M,hM⟩ := eventually_atTop.mp
      (hconv.eventually (isClosed_closure.isOpen_compl.mem_nhds hn))
    obtain ⟨n,hnM,hna⟩ := hf M
    exact hM n hnM (subset_closure hna)
  refine ⟨A,(hF A hA).1,hxA,(closure_mono (hF A hA).2).trans hVU,?_⟩
  intro M
  obtain ⟨n,hn,hna⟩ := hf M
  exact ⟨n+N,by omega,hna⟩

/-- Pointwise cs-star information at B suffices; the given k-network
supplies the witnesses at all other points. -/
theorem csStar_with_countable_exceptional_set (P : Set (Set X)) (hP : KNetwork P)
    (shrink : regularShrink X) (B : Set X) (hB : B.Countable) (hpc : PointCountable P)
    (hGood : ∀ x ∉ B, {C ∈ closure '' P | x ∈ C}.Countable)
    (N : X → Set (Set X)) (hN : ∀ x ∈ B, (N x).Countable)
    (hLocal : ∀ x ∈ B, ∀ (g : ℕ → X), Tendsto g atTop (𝓝 x) → ∀ U,
      IsOpen U → x ∈ U → ∃ A ∈ N x, x ∈ A ∧ A ⊆ U ∧ ∀ n, ∃ m ≥ n, g m ∈ A) :
    ∃ Q : Set (Set X), PointCountable Q ∧ CSStar Q := by
  let L := ⋃ x ∈ B, N x
  have hLc : L.Countable := hB.biUnion hN
  refine ⟨(trim B '' P) ∪ L,?_,?_⟩
  · intro x
    have ht := point_countable_trim B P (countable_active B P hB hpc) hGood x
    refine Set.Countable.mono ?_ (ht.union hLc)
    rintro A ⟨hA,hxA⟩
    exact hA.elim (fun h => Or.inl ⟨h,hxA⟩) Or.inr
  · intro g x hg U hU hxU
    by_cases hx : x ∈ B
    · obtain ⟨A,hA,hxA,hAU,hseq⟩ := hLocal x hx g hg U hU hxU
      exact ⟨A,Or.inr (mem_iUnion₂.mpr ⟨x,hx,hA⟩),hxA,hAU,hseq⟩
    · obtain ⟨A,hA,hxa,hAu,hf⟩ := original_terms_closed_label P hP shrink g x hg U hU hxU
      have hxt : x ∈ trim B A := by
        classical
        unfold trim
        split_ifs
        · exact hxa
        · exact ⟨hxa,hx⟩
      refine ⟨trim B A,Or.inl ⟨A,hA,rfl⟩,hxt,(trim_subset_closure B A).trans hAu,?_⟩
      intro k
      obtain ⟨n,hn,ha⟩ := hf k
      exact ⟨n,hn,subset_trim B A ha⟩

def CountableCSStarAt (x : X) : Prop :=
  ∃ N : Set (Set X), N.Countable ∧ ∀ (g : ℕ → X), Tendsto g atTop (𝓝 x) → ∀ U,
    IsOpen U → x ∈ U → ∃ A ∈ N, x ∈ A ∧ A ⊆ U ∧ ∀ n, ∃ m ≥ n, g m ∈ A

/-- With countably many closure-overlap exceptions, the only remaining
obligation is ordinary countable cs-star character at those same points. -/
theorem iff_csStar_at_exceptions (P : Set (Set X)) (hP : KNetwork P)
    (shrink : regularShrink X) (B : Set X) (hB : B.Countable) (hpc : PointCountable P)
    (hGood : ∀ x ∉ B, {C ∈ closure '' P | x ∈ C}.Countable) :
    (∃ Q : Set (Set X), PointCountable Q ∧ CSStar Q) ↔
      ∀ x ∈ B, CountableCSStarAt x := by
  classical
  constructor
  · rintro ⟨Q, hCount, hCS⟩ x _
    refine ⟨{A ∈ Q | x ∈ A},hCount x,?_⟩
    intro g hg U hU hx
    obtain ⟨A,hA,hxA,hAU,ht⟩ := hCS g x hg U hU hx
    exact ⟨A,⟨hA,hxA⟩,hxA,hAU,ht⟩
  · intro h
    let N (x : X) : Set (Set X) := if hx : x ∈ B then (h x hx).choose else ∅
    have hN : ∀ x ∈ B, (N x).Countable := by
      intro x hx
      simpa [N,hx] using (h x hx).choose_spec.1
    have hLocal : ∀ x ∈ B, ∀ (g : ℕ → X), Tendsto g atTop (𝓝 x) → ∀ U,
      IsOpen U → x ∈ U →
        ∃ A ∈ N x, x ∈ A ∧ A ⊆ U ∧ ∀ n, ∃ m ≥ n, g m ∈ A := by
      intro x hx g hg U hU hxU
      simpa [N,hx] using (h x hx).choose_spec.2 g hg U hU hxU
    exact csStar_with_countable_exceptional_set P hP shrink B hB hpc hGood N hN hLocal

#print axioms iff_csStar_at_exceptions
#print axioms countable_active
#print axioms subset_trim
#print axioms point_countable_trim
#print axioms original_terms_closed_label
#print axioms csStar_with_countable_exceptional_set
end ExceptionalClosures
